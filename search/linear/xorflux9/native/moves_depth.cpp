// moves_depth.cpp -- native body of ``depth.repair`` (moves/depth.py), contract E2, and of its
// ``repair_to`` (the engine's seed repair).
//
// Registered names:
//   "depth.repair"           the move (same trace, work, state and RNG draws as DepthRepair.propose)
//   "depth.repair.repair_to" DepthRepair.repair_to(state, goal, rng, budget, tries) through the
//                            propose() call: best_key = [goal, tries]; it edits the state with no
//                            journal left open (like the Python method, which commits its own
//                            journals) and returns Proposal(journal=None, trace={"ok": bool}).
//                            Not a Python move name, so the engine never schedules it.
#include <algorithm>
#include <memory>
#include <stdexcept>
#include <vector>

#include "moves.hpp"
#include "rebuild.hpp"

namespace xf {

namespace {

class DepthRepairN : public NativeMove {
public:
    explicit DepthRepairN(const Params& p, bool repair_to_mode) : repair_to_mode_(repair_to_mode) {
        const std::string s = "moves.depth.repair.";
        squeeze_ = p.get_bool(s + "squeeze");
        injections_ = p.get_int(s + "injections");
        shallow_pairs_ = p.get_int(s + "shallow_pairs");
        extra_cost_ = p.get_int(s + "extra_cost");
        beam_.beam_width = p.get_int("moves.rebuild.beam_width");
        beam_.max_states = p.get_int(s + "max_states");
        beam_.lookahead = p.get_double("moves.rebuild.lookahead");
        beam_.complete_head = p.get_int("moves.rebuild.complete_head");
        beam_.complete_every = p.get_int("moves.rebuild.complete_every");
        limit_ = p.get_int("telemetry.trace_values_max", 16);
        const Value& obj = p.objective();
        const Value* dc = obj.find("depth_cap");
        has_real_cap_ = dc != nullptr && !dc->is_none();
        real_cap_ = has_real_cap_ ? dc->as_int() : 0;
        const Value* kind = obj.find("kind");
        // depth_first: getattr(objective, "kind", "gates") in ("depth_then_gates",)
        depth_first_ = kind != nullptr && kind->kind() == Value::Str && kind->as_str() == "depth_then_gates";
    }

    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        if (repair_to_mode_) return repair_to_call(st, rng, budget, ctx);
        MoveResult r;
        const int64_t work0 = budget.used;
        // ---- goal
        const int d = st.depth();
        bool has_goal = false, has_depth0 = d >= 0;
        int64_t goal = 0;
        const char* mode = nullptr;
        if (d >= 0) {
            if (has_real_cap_ && d > real_cap_) {
                goal = real_cap_;
                mode = "cap";
                has_goal = true;
            } else if (d > 0 && (squeeze_ || depth_first_)) {
                goal = d - 1;
                mode = "squeeze";
                has_goal = true;
            }
        }
        const int64_t size0 = st.count();
        Value& trace = r.trace;
        trace["components"] = Value::list({Value::str("depth.repair")});
        trace["mode"] = mode ? Value::str(mode) : Value();
        trace["goal"] = has_goal ? Value(goal) : Value();
        trace["depth_before"] = has_depth0 ? Value(static_cast<int64_t>(d)) : Value();
        trace["size_before"] = size0;
        {
            Value params = Value::dict();
            params["mode"] = mode ? Value::str(mode) : Value();
            params["goal"] = has_goal ? Value(goal) : Value();
            params["injections"] = injections_;
            params["shallow_pairs"] = shallow_pairs_;
            params["max_states"] = beam_.max_states;
            trace["params"] = params;
        }
        if (!has_goal) {
            trace["reason"] = Value::str("no_goal");
            r.work = budget.used - work0;
            return r;
        }
        if (rb::min_depth_of(st) > goal) {
            trace["reason"] = Value::str("goal_below_popcount_bound");
            r.work = budget.used - work0;
            return r;
        }
        int64_t ndeep = 0;
        bank(st, goal, rng, 1, ndeep);
        trace["extras"] = static_cast<int64_t>(extras_.size());
        trace["deep"] = ndeep;
        JournalRef journal = st.journal();
        for (const Mask& m : extras_) st.add(m);
        budget.tick(1 + static_cast<int64_t>(extras_.size()));
        if (!targets_within(st, goal)) {
            st.rollback(journal);
            trace["reason"] = Value::str("bank_too_deep");
            r.work = budget.used - work0;
            return r;
        }
        set_costs(st);
        rb::ReconStats stats;
        const std::vector<const rb::Recipes*> none;
        bool got = recon_.run(st, rng, beam_, budget, static_cast<int>(goal), &cost_, none, chosen_, stats);
        trace["deadline"] = stats.to_value();
        trace["components"].append(Value::str("inject"));
        trace["components"].append(Value::str("rebuild.deadline"));
        if (!got) {
            st.rollback(journal);
            trace["reason"] = Value::str("rebuild_failed");
            r.work = budget.used - work0;
            return r;
        }
        commit(st);
        trace["components"].append(Value::str("trim"));
        std::vector<Mask> added, removed;
        st.journal_changes(journal, added, removed);
        if (added.empty() && removed.empty()) {
            st.rollback(journal);
            trace["reason"] = Value::str("unchanged");
            r.work = budget.used - work0;
            return r;
        }
        rb::diff_fields_into(trace, added, removed, limit_);
        trace["size_after"] = st.count();
        const int d1 = st.depth();
        trace["depth_after"] = d1 >= 0 ? Value(static_cast<int64_t>(d1)) : Value();
        r.has_journal = true;
        r.journal = journal;
        r.work = budget.used - work0;
        return r;
    }

    // py DepthRepair.repair_to(state, goal, rng, budget, tries)
    bool repair_to(ValueSet& st, int64_t goal, PyRandom& rng, Budget& budget, int64_t tries) {
        if (rb::min_depth_of(st) > goal) return false;
        for (;;) {
            int d = st.depth();
            if (d < 0) throw std::invalid_argument("repair_to: the state is not ok()");
            if (d <= goal) break;
            const int64_t step = d - 1;
            bool done = false;
            for (int64_t i = 0; i < tries; ++i) {
                if (budget.exhausted()) return false;
                JournalRef journal = st.journal();
                int64_t ndeep = 0;
                const int64_t scale = i < 62 ? (int64_t(1) << i) : INT64_MAX;
                bank(st, step, rng, scale, ndeep);
                for (const Mask& m : extras_) st.add(m);
                budget.tick(1 + static_cast<int64_t>(extras_.size()));
                if (targets_within(st, step)) {
                    set_costs(st);
                    rb::ReconStats stats;
                    const std::vector<const rb::Recipes*> none;
                    if (recon_.run(st, rng, beam_, budget, static_cast<int>(step), &cost_, none, chosen_, stats)) {
                        commit(st);
                        int dd = st.depth();
                        if (dd >= 0 && dd <= step) {
                            st.commit(journal);
                            done = true;
                            break;
                        }
                    }
                }
                st.rollback(journal);
            }
            if (!done) return false;
        }
        return true;
    }

private:
    MoveResult repair_to_call(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) {
        const auto& args = ctx.best_key.items();
        if (args.size() != 2) throw std::invalid_argument("depth.repair.repair_to: best_key must be [goal, tries]");
        MoveResult r;
        const int64_t work0 = budget.used;
        bool ok = repair_to(st, args[0].as_int(), rng, budget, args[1].as_int());
        r.trace["ok"] = ok;
        r.work = budget.used - work0;
        return r;
    }

    // all(level.get(t, goal + 1) <= goal for non-input targets)
    static bool targets_within(const ValueSet& st, int64_t goal) {
        for (const Mask& t : st.targets()) {
            if (t.is_zero() || st.is_input_mask(t)) continue;
            int32_t lt = st.level_of(t);
            if (lt < 0 || lt > goal) return false;
        }
        return true;
    }

    // py _bank(state, goal, rng, scale): fills extras_ (sorted, not in U); ndeep = len(deep)
    void bank(const ValueSet& st, int64_t goal, PyRandom& rng, int64_t scale, int64_t& ndeep) {
        deep_.clear();
        shallow_.clear();
        for (Slot s : st.alive_slots()) {
            int32_t lv = st.level(s);
            if (lv < 0) continue;
            if (!st.is_input(s)) {
                if (st.is_target(s) ? lv > goal : lv > goal - 1) deep_.push_back(st.mask(s));
            }
            if (lv <= goal - 2) shallow_.push_back(st.mask(s));
        }
        std::sort(deep_.begin(), deep_.end());
        std::sort(shallow_.begin(), shallow_.end());
        ndeep = static_cast<int64_t>(deep_.size());
        out_.clear();
        if (!shallow_.empty()) {
            const int64_t ns = static_cast<int64_t>(shallow_.size());
            const int64_t e = goal - 1 > 0 ? goal - 1 : 0;
            const int64_t lim = e < 62 ? (int64_t(1) << e) : INT64_MAX;
            const int64_t ninj = mul_sat(injections_, scale);
            for (const Mask& v : deep_) {
                for (int64_t i = 0; i < ninj; ++i) {
                    Mask m = v ^ shallow_[static_cast<size_t>(rng.randrange(ns))];
                    int pc = m.popcount();
                    if (1 < pc && pc <= lim) out_.push_back(m);
                }
            }
            const int64_t npairs = mul_sat(shallow_pairs_, scale);
            for (int64_t i = 0; i < npairs; ++i) {
                const Mask& a = shallow_[static_cast<size_t>(rng.randrange(ns))];
                const Mask& b = shallow_[static_cast<size_t>(rng.randrange(ns))];
                Mask m = a ^ b;
                if (m.popcount() > 1) out_.push_back(m);
            }
        }
        std::sort(out_.begin(), out_.end());
        out_.erase(std::unique(out_.begin(), out_.end()), out_.end());
        extras_.clear();
        for (const Mask& m : out_)
            if (!st.contains(m)) extras_.push_back(m);
    }

    static int64_t mul_sat(int64_t a, int64_t b) {
        if (a <= 0 || b <= 0) return 0;
        if (a > INT64_MAX / b) return INT64_MAX;
        return a * b;
    }

    // cost = dict.fromkeys(extras, extra_cost), slot-indexed (default 1)
    void set_costs(const ValueSet& st) {
        cost_.assign(st.slot_capacity(), 1.0);
        for (const Mask& m : extras_) {
            Slot s = st.slot_of(m);
            if (s >= 0) cost_[static_cast<size_t>(s)] = static_cast<double>(extra_cost_);
        }
    }

    void commit(ValueSet& st) {
        masks_.clear();
        for (Slot s : chosen_) masks_.push_back(st.mask(s));
        rb::commit_choice(st, masks_);
    }

    bool repair_to_mode_;
    bool squeeze_;
    int64_t injections_, shallow_pairs_, extra_cost_;
    rb::DeadlineParams beam_;
    int64_t limit_;
    bool has_real_cap_;
    int64_t real_cap_;
    bool depth_first_;
    rb::Reconstructor recon_;
    std::vector<Mask> deep_, shallow_, out_, extras_, masks_;
    std::vector<Slot> chosen_;
    std::vector<double> cost_;
};

}  // namespace

std::unique_ptr<NativeMove> make_depth_repair(const Params& p) {
    return std::unique_ptr<NativeMove>(new DepthRepairN(p, false));
}

std::unique_ptr<NativeMove> make_depth_repair_to(const Params& p) {
    return std::unique_ptr<NativeMove>(new DepthRepairN(p, true));
}

}  // namespace xf
