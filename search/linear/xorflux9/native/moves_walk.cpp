// moves_walk.cpp -- native bodies of walk.remove1 and walk.expand (exact twins of moves/walk.py).
//
// Contract E2 (V9-ARCHITECTURE.md): for the same state, move memory, knobs, budget and RNG
// state, each body returns the same Proposal as the Python move (None / journal or not, trace
// with the same keys, values and key order, work, deterministic = True as in Python) and leaves
// the same state and memory.  Every RNG draw happens in the Python order over the same sorted
// data:
//   remove1: rng.choice(helpers); rank_repairs: shuffle(sorted cands); choose_repair:
//            rng.choice(ties) only with more than one tie.
//   expand:  rng.sample(helpers, k); per victim _firsts: shuffle(cands), rng.sample(tail, ...);
//            per first value rank_repairs + choose_repair; final rng.choice(best results).
// Python sorts are stable, so every key sort is std::stable_sort.
//
// Move memory (walk.remove1 only): {"dead_on": hash(state.key()), "dead": sorted victims} or
// {} when ``dead`` is empty, exactly Python's RemoveOne.state(); the hash is CPython's
// frozenset hash (mc::key_hash), so a checkpoint of either backend resumes on the other.
#include <algorithm>
#include <memory>
#include <string>
#include <utility>
#include <vector>

#include "moves.hpp"
#include "moves_common.hpp"

namespace xf {

namespace {

enum class Rank { WeightReuse, Weight, Random };

Rank parse_rank(const std::string& s) {
    if (s == "weight_reuse") return Rank::WeightReuse;
    if (s == "weight") return Rank::Weight;
    if (s == "random") return Rank::Random;
    throw std::invalid_argument("moves.walk.repair.rank: unknown rule " + s);
}

// Result of choose_repair.
struct Choice {
    bool found = false;
    Mask w{};
    int64_t size = 0;
    int64_t rank = 0;
    int64_t evaluated = 0;
    int64_t feasible = 0;
};

// Shared machinery of the walk moves (Python _WalkMove + the module-level repair helpers).
class WalkBase : public NativeMove {
protected:
    explicit WalkBase(const Params& p)
        : rank_name_(p.get_str("moves.walk.repair.rank")),
          rank_(parse_rank(rank_name_)),
          top_k_(mc::py_int(p.setting("moves.walk.repair.top_k"))),
          peel_(p.get_bool("moves.walk.repair.local_peel")),
          limit_(mc::trace_limit(p)) {}

    std::string rank_name_;
    Rank rank_;
    int64_t top_k_;
    bool peel_;
    int64_t limit_;

    // scratch (no allocation per proposal in steady state)
    std::vector<Mask> helpers_, cands_, ranked_, added_, removed_, parts_, pcand_, avail_;
    std::vector<std::pair<int64_t, Mask>> ties_;
    std::vector<std::pair<std::pair<int, int64_t>, Mask>> keyed_;
    std::vector<Slot> stuck_;
    ValueSet::PartnerMap partners_;

    Value params_value() const {
        Value d = Value::dict();
        d["rank"] = Value::str(rank_name_);
        d["top_k"] = top_k_;
        d["local_peel"] = peel_;
        return d;
    }

    // Python _finish: trace.update(diff_fields(journal.changes())), size_after, Proposal.
    MoveResult finish(ValueSet& st, JournalRef j, Value& trace, const Budget& budget, int64_t work0) {
        st.journal_changes(j, added_, removed_);
        mc::diff_fields(trace, added_, removed_, limit_);
        trace["size_after"] = st.count();
        MoveResult r;
        r.has_journal = true;
        r.journal = j;
        r.trace = std::move(trace);
        r.work = budget.used - work0;
        return r;
    }

    // Python _noop: Proposal(journal=None) with trace["reason"].
    static MoveResult noop(Value& trace, const char* reason, const Budget& budget, int64_t work0) {
        trace["reason"] = Value::str(reason);
        MoveResult r;
        r.trace = std::move(trace);
        r.work = budget.used - work0;
        return r;
    }

    // Python rank_repairs(state, cands, rng, rule, top_k) into ``out``.
    void rank_repairs(ValueSet& st, const std::vector<Mask>& cands, PyRandom& rng, int64_t top_k,
                      std::vector<Mask>& out) {
        out.assign(cands.begin(), cands.end());
        std::sort(out.begin(), out.end());
        rng.shuffle(out);
        if (rank_ == Rank::Random || out.size() <= 1) return;
        if (rank_ == Rank::Weight || static_cast<int64_t>(out.size()) <= top_k) {
            std::stable_sort(out.begin(), out.end(),
                             [](const Mask& a, const Mask& b) { return a.popcount() < b.popcount(); });
            return;
        }
        // reuse[w] = #{p realized : w ^ p realized}
        avail_.clear();
        for (Slot s : st.alive_slots())
            if (st.realized(s)) avail_.push_back(st.mask(s));
        keyed_.clear();
        keyed_.reserve(out.size());
        for (const Mask& w : out) {
            int64_t c = 0;
            for (const Mask& p : avail_)
                if (st.level_of(w ^ p) >= 0) ++c;
            keyed_.push_back({{w.popcount(), -c}, w});
        }
        std::stable_sort(keyed_.begin(), keyed_.end(),
                         [](const std::pair<std::pair<int, int64_t>, Mask>& a,
                            const std::pair<std::pair<int, int64_t>, Mask>& b) { return a.first < b.first; });
        for (size_t i = 0; i < out.size(); ++i) out[i] = keyed_[i].second;
    }

    void add_with(ValueSet& st, const Mask& w, const ValueSet::PartnerMap* partners) {
        size_t k = 0;
        const Mask* p = partners != nullptr ? partners->get(w, k) : nullptr;
        if (p != nullptr) {
            st.add(w, p, k);
        } else {
            st.add(w);
        }
    }

    // Python choose_repair(state, ranked, rng, top_k, peel, budget, require, partners).
    Choice choose_repair(ValueSet& st, const std::vector<Mask>& ranked, PyRandom& rng, int64_t top_k,
                         Budget& budget, const Mask* require, size_t nrequire,
                         const ValueSet::PartnerMap* partners) {
        Choice c;
        bool have_best = false;
        int64_t best_size = 0;
        ties_.clear();
        const size_t n = std::min(ranked.size(), static_cast<size_t>(top_k));
        for (size_t i = 0; i < n; ++i) {
            const Mask w = ranked[i];
            if (!budget.tick()) break;
            ++c.evaluated;
            JournalRef mark = st.journal();
            add_with(st, w, partners);
            if (st.ok()) {
                ++c.feasible;
                if (peel_) mc::local_peel(st, w, parts_, pcand_);
                st.trim();
                bool keep = st.contains(w);
                for (size_t r = 0; keep && r < nrequire; ++r) keep = st.contains(require[r]);
                if (keep) {
                    int64_t size = st.count();
                    if (!have_best || size < best_size) {
                        have_best = true;
                        best_size = size;
                        ties_.clear();
                        ties_.push_back({static_cast<int64_t>(i), w});
                    } else if (size == best_size) {
                        ties_.push_back({static_cast<int64_t>(i), w});
                    }
                }
            }
            st.rollback(mark);
        }
        if (ties_.empty()) return c;
        const std::pair<int64_t, Mask>& t = ties_.size() == 1 ? ties_[0] : rng.choice(ties_);
        c.found = true;
        c.rank = t.first;
        c.w = t.second;
        c.size = best_size;
        return c;
    }

    // Python apply_repair(state, w, peel, partners).
    void apply_repair(ValueSet& st, const Mask& w, const ValueSet::PartnerMap* partners) {
        add_with(st, w, partners);
        if (peel_) mc::local_peel(st, w, parts_, pcand_);
        st.trim();
    }

    void undo_stuck(const ValueSet& st, UndoRef u, std::vector<Slot>& out) const {
        out.clear();
        const size_t k = st.undo_stuck_count(u);
        for (size_t i = 0; i < k; ++i) out.push_back(st.undo_stuck(u, i));
    }
};

// --------------------------------------------------------------------------- walk.remove1
class RemoveOne : public WalkBase {
public:
    explicit RemoveOne(const Params& p)
        : WalkBase(p),
          skip_dead_(p.get_bool("moves.walk.remove1.skip_dead")),
          tries_(mc::py_int(p.setting("moves.walk.remove1.tries"))) {}

    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        (void)ctx;
        const int64_t work0 = budget.used;
        mc::helpers_unsorted(st, helpers_);  // helpers_of(state), order resolved at the draw
        Value trace = Value::dict();
        trace["components"] = Value::list({Value::str("remove1")});
        trace["size_before"] = st.count();
        if (helpers_.empty()) return noop(trace, "no_helpers", budget, work0);
        bool have_on = false;
        int64_t on = 0;
        if (!dead_.empty()) {
            on = mc::key_hash(st);
            have_on = true;
            if (!(has_dead_on_ && on == dead_on_)) {
                dead_.clear();
            } else {
                trace["dead"] = static_cast<int64_t>(dead_.size());
                size_t j = 0;
                for (size_t i = 0; i < helpers_.size(); ++i)
                    if (!std::binary_search(dead_.begin(), dead_.end(), helpers_[i])) helpers_[j++] = helpers_[i];
                helpers_.resize(j);
                if (helpers_.empty()) return noop(trace, "all_dead", budget, work0);
            }
        }
        Mask v = mc::choice_sorted(rng, helpers_);  // rng.choice(helpers)
        trace["params"] = params_value();
        if (tries_ <= 1) {
            trace["victims"] = Value::list({Value::mask(v)});
            Outcome out = Outcome::Edited;
            int64_t evaluated = -1, candidates = -2;
            MoveResult prop = remove_and_repair(st, rng, budget, v, trace, work0, out, evaluated, candidates);
            mark_dead(st, prop, out, evaluated, candidates, v, have_on, on);
            return prop;
        }
        // Python: tries > 1, a fresh copy of the trace per victim; the last one is returned
        // with ``victims`` (every victim tried, in order) and ``tries``.
        const Value base = trace;
        Value victims = Value::list();
        int64_t ntried = 0;
        MoveResult prop;
        for (;;) {
            ++ntried;
            victims.append(Value::mask(v));
            Value t = base;
            t["victims"] = victims;
            Outcome out = Outcome::Edited;
            int64_t evaluated = -1, candidates = -2;
            prop = remove_and_repair(st, rng, budget, v, t, work0, out, evaluated, candidates);
            mark_dead(st, prop, out, evaluated, candidates, v, have_on, on);
            if (prop.has_journal || ntried >= tries_ || budget.exhausted()) break;
            // helpers = [h for h in helpers if h != v] (order is free: choice_sorted)
            size_t j = 0;
            for (size_t i = 0; i < helpers_.size(); ++i)
                if (helpers_[i] != v) helpers_[j++] = helpers_[i];
            helpers_.resize(j);
            if (helpers_.empty()) break;
            v = mc::choice_sorted(rng, helpers_);
        }
        prop.trace["tries"] = ntried;
        return prop;
    }

    Value memory() const override {
        Value m = Value::dict();
        if (dead_.empty()) return m;
        m["dead_on"] = has_dead_on_ ? Value(dead_on_) : Value();
        Value d = Value::list();
        for (const Mask& x : dead_) d.append(Value::mask(x));
        m["dead"] = d;
        return m;
    }

    void load_memory(const Value& data) override {
        const Value* on = data.find("dead_on");
        has_dead_on_ = on != nullptr && !on->is_none();
        dead_on_ = has_dead_on_ ? on->as_int() : 0;
        dead_.clear();
        if (const Value* d = data.find("dead")) {
            if (!d->is_none())
                for (const Value& x : d->items()) dead_.push_back(x.as_mask());
        }
        std::sort(dead_.begin(), dead_.end());
        dead_.erase(std::unique(dead_.begin(), dead_.end()), dead_.end());
    }

private:
    enum class Outcome { Edited, NoRepair, NoFeasible };

    // Python RemoveOne._mark_dead: only outcomes that do not depend on the RNG (no candidate
    // at all, or every candidate scored and none feasible) make ``v`` dead on this state.
    void mark_dead(const ValueSet& st, const MoveResult& prop, Outcome out, int64_t evaluated,
                   int64_t candidates, const Mask& v, bool& have_on, int64_t& on) {
        if (skip_dead_ && !prop.has_journal &&
            (out == Outcome::NoRepair || (out == Outcome::NoFeasible && evaluated == candidates))) {
            if (!have_on) {
                on = mc::key_hash(st);
                have_on = true;
            }
            if (!(has_dead_on_ && on == dead_on_)) {
                dead_.clear();
                dead_on_ = on;
                has_dead_on_ = true;
            }
            auto it = std::lower_bound(dead_.begin(), dead_.end(), v);
            if (it == dead_.end() || *it != v) dead_.insert(it, v);
        }
    }

    // Python _WalkMove._remove_and_repair(ctx, (v,), trace, work0).
    MoveResult remove_and_repair(ValueSet& st, PyRandom& rng, Budget& budget, const Mask& v, Value& trace,
                                 int64_t work0, Outcome& out, int64_t& evaluated, int64_t& candidates) {
        JournalRef journal = st.journal();
        UndoRef undo = st.remove(&v, 1);
        budget.tick();
        if (!st.undo_stuck_has_target(undo)) {
            st.trim();
            trace["components"].append(Value::str("free"));
            trace["components"].append(Value::str("trim"));
            return finish(st, journal, trace, budget, work0);
        }
        undo_stuck(st, undo, stuck_);
        partners_.clear();
        st.valid_repairs(stuck_, &v, 1, cands_, &partners_);
        budget.tick(1 + static_cast<int64_t>(cands_.size()));
        trace["stuck"] = static_cast<int64_t>(stuck_.size());
        candidates = static_cast<int64_t>(cands_.size());
        trace["candidates"] = candidates;
        if (cands_.empty()) {
            st.rollback(journal);
            out = Outcome::NoRepair;
            return noop(trace, "no_repair", budget, work0);
        }
        rank_repairs(st, cands_, rng, top_k_, ranked_);
        Choice c = choose_repair(st, ranked_, rng, top_k_, budget, nullptr, 0, &partners_);
        evaluated = c.evaluated;
        trace["evaluated"] = c.evaluated;
        trace["feasible"] = c.feasible;
        if (!c.found) {
            st.rollback(journal);
            out = Outcome::NoFeasible;
            return noop(trace, "no_feasible_repair", budget, work0);
        }
        apply_repair(st, c.w, &partners_);
        trace["rank"] = c.rank;
        Value& comp = trace["components"];
        comp.append(Value::str("repair"));
        if (peel_) comp.append(Value::str("local_peel"));
        comp.append(Value::str("trim"));
        return finish(st, journal, trace, budget, work0);
    }

    bool skip_dead_;
    int64_t tries_;
    bool has_dead_on_ = false;
    int64_t dead_on_ = 0;
    std::vector<Mask> dead_;  // ascending, distinct
};

// --------------------------------------------------------------------------- walk.expand
class Expand : public WalkBase {
public:
    explicit Expand(const Params& p)
        : WalkBase(p),
          victims_(mc::py_int(p.setting("moves.walk.expand.victims"))),
          firsts_(mc::py_int(p.setting("moves.walk.expand.first_candidates"))),
          head_fraction_(p.get_double("moves.walk.expand.head_fraction")),
          second_k_(mc::py_int(p.setting("moves.walk.expand.second_k"))),
          results_k_(mc::py_int(p.setting("moves.walk.expand.results"))) {}

    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        (void)ctx;
        const int64_t work0 = budget.used;
        mc::helpers_unsorted(st, helpers_);
        const int64_t size0 = st.count();
        Value trace = Value::dict();
        trace["components"] = Value::list({Value::str("remove1")});
        trace["size_before"] = size0;
        if (helpers_.empty()) return noop(trace, "no_helpers", budget, work0);
        // Distinct uniform victims.
        const size_t nv = std::min(helpers_.size(), static_cast<size_t>(std::max<int64_t>(victims_, 0)));
        mc::sample_sorted(rng, helpers_, nv, idx_, ranks_, order_);  // rng.sample(helpers, nv)
        const std::vector<Mask>& order = order_;
        Value params = params_value();
        params["victims"] = victims_;
        params["firsts"] = firsts_;
        params["second_k"] = second_k_;
        trace["params"] = std::move(params);
        JournalRef journal = st.journal();
        tried_.clear();
        int64_t firsts_total = 0;
        results_.clear();
        int64_t tests = 0;
        for (const Mask& v : order) {
            if (budget.exhausted()) break;
            tried_.push_back(v);
            JournalRef mark0 = st.journal();
            UndoRef undo = st.remove(&v, 1);
            budget.tick();
            if (!st.undo_stuck_has_target(undo)) {
                st.rollback(mark0);  // a free removal is remove1's job
                continue;
            }
            undo_stuck(st, undo, stuck_);
            stuck_masks_.clear();
            for (Slot s : stuck_) stuck_masks_.push_back(st.mask(s));
            int64_t n_firsts = firsts_of(st, v, rng);
            firsts_total += n_firsts;
            budget.tick(1 + n_firsts);
            for (const Mask& first : first_list_) {
                if (!budget.tick()) break;
                JournalRef mark1 = st.journal();
                st.add(first);
                if (st.level_of(first) >= 0) {
                    stuck2_.clear();
                    for (const Mask& m : stuck_masks_) {
                        Slot s = st.slot_of(m);
                        if (s >= 0 && !st.realized(s)) stuck2_.push_back(s);
                    }
                    partners_.clear();
                    const Mask forbid[2] = {v, first};
                    st.valid_repairs(stuck2_, forbid, 2, seconds_, &partners_);
                    budget.tick(1 + static_cast<int64_t>(seconds_.size()));
                    tests += static_cast<int64_t>(seconds_.size());
                    if (!seconds_.empty()) {
                        rank_repairs(st, seconds_, rng, second_k_, ranked_);
                        Choice c = choose_repair(st, ranked_, rng, second_k_, budget, &first, 1, &partners_);
                        if (c.found) results_.push_back(Result{c.size, v, first, c.w});
                    }
                }
                st.rollback(mark1);
                if (static_cast<int64_t>(results_.size()) >= results_k_) break;
            }
            st.rollback(mark0);
            if (static_cast<int64_t>(results_.size()) >= results_k_) break;
        }
        trace["victims"] = mc::clip(tried_, limit_);
        trace["firsts"] = firsts_total;
        trace["tests"] = tests;
        if (results_.empty()) {
            st.rollback(journal);
            return noop(trace, "no_expansion", budget, work0);
        }
        int64_t best = results_[0].size;
        for (const Result& r : results_) best = std::min(best, r.size);
        best_results_.clear();
        for (const Result& r : results_)
            if (r.size == best) best_results_.push_back(r);
        const Result pick = rng.choice(best_results_);
        st.remove(&pick.v, 1);
        st.add(pick.first);
        apply_repair(st, pick.second, nullptr);
        trace["victim"] = Value::mask(pick.v);
        trace["first"] = Value::mask(pick.first);
        trace["second"] = Value::mask(pick.second);
        trace["results"] = static_cast<int64_t>(results_.size());
        Value& comp = trace["components"];
        comp.append(Value::str("first.unlock"));
        comp.append(Value::str("second.repair"));
        if (peel_) comp.append(Value::str("local_peel"));
        comp.append(Value::str("trim"));
        return finish(st, journal, trace, budget, work0);
    }

private:
    struct Result {
        int64_t size;
        Mask v, first, second;
    };

    // Python Expand._firsts(state, stuck, (v,), rng) -> (first_list_, n).
    int64_t firsts_of(ValueSet& st, const Mask& v, PyRandom& rng) {
        first_list_.clear();
        st.repair_candidates(stuck_, &v, 1, fc_);  // ascending
        if (fc_.empty()) return 0;
        // A value that repairs everything alone is remove1's step.
        size_t j = 0;
        for (size_t i = 0; i < fc_.size(); ++i)
            if (!st.unlocks(fc_[i], stuck_)) fc_[j++] = fc_[i];
        fc_.resize(j);
        // unlock_counts: stuck values each candidate builds directly with a realized partner
        fkeyed_.clear();
        for (const Mask& w : fc_) {
            int64_t c = 0;
            for (const Mask& s : stuck_masks_)
                if (st.level_of(s ^ w) >= 0) ++c;
            fkeyed_.push_back({{-c, w.popcount()}, w});
        }
        const int64_t n = static_cast<int64_t>(fc_.size());
        rng.shuffle(fkeyed_);  // shuffling (key, w) pairs == shuffling w (keys are per value)
        std::stable_sort(fkeyed_.begin(), fkeyed_.end(),
                         [](const std::pair<std::pair<int64_t, int>, Mask>& a,
                            const std::pair<std::pair<int64_t, int>, Mask>& b) { return a.first < b.first; });
        // head_n = max(1, int(self.firsts * self.head_fraction))
        int64_t head_n = static_cast<int64_t>(static_cast<double>(firsts_) * head_fraction_);
        if (head_n < 1) head_n = 1;
        const size_t hn = std::min(fkeyed_.size(), static_cast<size_t>(head_n));
        for (size_t i = 0; i < hn; ++i) first_list_.push_back(fkeyed_[i].second);
        tail_.clear();
        for (size_t i = hn; i < fkeyed_.size(); ++i) tail_.push_back(fkeyed_[i].second);
        const int64_t rest = firsts_ - static_cast<int64_t>(first_list_.size());
        if (rest > 0 && !tail_.empty()) {
            std::vector<Mask> more = rng.sample(tail_, std::min(static_cast<size_t>(rest), tail_.size()));
            first_list_.insert(first_list_.end(), more.begin(), more.end());
        }
        return n;
    }

    int64_t victims_, firsts_;
    double head_fraction_;
    int64_t second_k_, results_k_;
    std::vector<Mask> tried_, stuck_masks_, first_list_, fc_, tail_, seconds_, order_;
    std::vector<size_t> idx_, ranks_;
    std::vector<Slot> stuck2_;
    std::vector<std::pair<std::pair<int64_t, int>, Mask>> fkeyed_;
    std::vector<Result> results_, best_results_;
};

}  // namespace

std::unique_ptr<NativeMove> make_walk_remove1(const Params& p) {
    return std::unique_ptr<NativeMove>(new RemoveOne(p));
}

std::unique_ptr<NativeMove> make_walk_expand(const Params& p) {
    return std::unique_ptr<NativeMove>(new Expand(p));
}

}  // namespace xf
