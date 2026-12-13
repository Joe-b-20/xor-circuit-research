// moves_lns.cpp -- native body of ``lns.rebuild`` (moves/lns.py), contract E2.
//
// Same destroy / bank / rebuild / peel sequence as LNSRebuild.propose, drawing the same random
// numbers in the same order, ticking the budget by the same amounts, building the same trace
// (keys and order) and keeping the same memory (pool and hot rings, peel_seen hashes, pending
// change), in the Python state() format, so a checkpoint resumes on either backend.
#include <algorithm>
#include <memory>
#include <stdexcept>
#include <unordered_set>
#include <vector>

#include "moves.hpp"
#include "rebuild.hpp"

namespace xf {

namespace {

// py _Ring: bounded list, O(1) append overwriting the oldest entry when full.
struct LnsRing {
    std::vector<Mask> items;
    size_t limit = 1;
    size_t pos = 0;
    bool unique = false;
    std::unordered_set<Mask, MaskHash> members;

    void add(const Mask& v) {
        if (unique) {
            if (members.count(v)) return;
            members.insert(v);
        }
        if (items.size() < limit) {
            items.push_back(v);
            return;
        }
        Mask old = items[pos];
        items[pos] = v;
        pos = (pos + 1) % limit;
        if (unique) members.erase(old);
    }
    Value ordered() const {
        Value out = Value::list();
        for (size_t i = pos; i < items.size(); ++i) out.append(Value::mask(items[i]));
        for (size_t i = 0; i < pos && i < items.size(); ++i) out.append(Value::mask(items[i]));
        return out;
    }
    const Mask& draw(PyRandom& rng) const {
        size_t n = items.size();
        size_t r = static_cast<size_t>(rng.randrange(static_cast<int64_t>(n)));
        return items[(pos + r) % n];
    }
    void load(const Value* values) {
        items.clear();
        pos = 0;
        members.clear();
        if (values == nullptr || values->is_none()) return;
        for (const Value& v : values->items()) add(v.as_mask());
    }
};

std::string str_setting(const Params& p, const std::string& key) { return p.get_str(key); }

class LNSRebuildN : public NativeMove {
public:
    explicit LNSRebuildN(const Params& p) {
        const std::string s = "moves.lns.rebuild.";
        op_w_[0] = p.get_double(s + "op_small");
        op_w_[1] = p.get_double(s + "op_cone");
        op_w_[2] = p.get_double(s + "op_big");
        for (const Value& v : p.setting(s + "small_p").items()) small_p_.push_back(v.as_double());
        if (small_p_.empty()) small_p_.push_back(1.0);
        int64_t cmin = p.get_int(s + "cone_min"), cmax = p.get_int(s + "cone_max");
        cone_ = {cmin, std::max(cmin, cmax)};
        int64_t bmin = p.get_int(s + "big_min"), bmax = p.get_int(s + "big_max");
        big_ = {bmin, std::max(bmin, bmax)};
        inject_cone_ = p.get_int(s + "inject_cone");
        inject_big_ = p.get_int(s + "inject_big");
        inject_inputs_ = p.get_int(s + "inject_inputs");
        draws_base_ = p.get_int(s + "draws_base");
        draws_extra_ = p.get_int(s + "draws_extra");
        pair_inputs_ = p.get_bool(s + "pair_inputs");
        hot_frac_ = p.get_double(s + "hot_frac");
        extra_cost_ = p.get_int(s + "extra_cost");
        vic_cost_ = p.get_int(s + "vic_cost");
        strategy_ = str_setting(p, s + "strategy");
        if (strategy_ != "greedy" && strategy_ != "deadline" && strategy_ != "mixed")
            throw std::invalid_argument("lns.rebuild: unknown strategy " + strategy_);
        deadline_p_ = p.get_double(s + "deadline_p");
        peel_ = str_setting(p, s + "peel") == "full";
        peel_window_ = p.get_int(s + "peel_window");
        peel_passes_ = p.get_double(s + "peel_passes");
        pool_init_ = p.get_int(s + "pool_init");
        peel_seen_max_ = p.get_int(s + "peel_seen_max");
        noise_ = p.get_double("moves.rebuild.noise");
        beam_.beam_width = p.get_int("moves.rebuild.beam_width");
        beam_.max_states = p.get_int(s + "deadline_states");
        beam_.lookahead = p.get_double("moves.rebuild.lookahead");
        beam_.complete_head = p.get_int("moves.rebuild.complete_head");
        beam_.complete_every = p.get_int("moves.rebuild.complete_every");
        limit_ = p.get_int("telemetry.trace_values_max", 16);
        int64_t pl = p.get_int(s + "pool_limit"), hl = p.get_int(s + "hot_limit");
        if (pl < 1 || hl < 1) throw std::invalid_argument("lns.rebuild: ring limits must be >= 1");
        pool_.limit = static_cast<size_t>(pl);
        pool_.unique = true;
        hot_.limit = static_cast<size_t>(hl);
        hot_.unique = false;
        op_total_ = rb::py_sum({op_w_[0], op_w_[1], op_w_[2]});
        small_total_ = rb::py_sum(small_p_);
    }

    Value memory() const override {
        Value d = Value::dict();
        d["pool"] = pool_.ordered();
        d["hot"] = hot_.ordered();
        std::vector<int64_t> ps(peel_seen_.begin(), peel_seen_.end());
        std::sort(ps.begin(), ps.end());
        Value pl = Value::list();
        for (int64_t h : ps) pl.append(Value(h));
        d["peel_seen"] = pl;
        Value pend = Value::list();
        for (const auto* vec : {&pend_new_, &pend_back_, &pend_gone_}) {
            Value l = Value::list();
            for (const Mask& m : *vec) l.append(Value::mask(m));
            pend.append(l);
        }
        d["pending"] = pend;
        return d;
    }

    void load_memory(const Value& data) override {
        pool_.load(data.find("pool"));
        hot_.load(data.find("hot"));
        peel_seen_.clear();
        if (const Value* ps = data.find("peel_seen"))
            if (!ps->is_none())
                for (const Value& h : ps->items()) peel_seen_.insert(h.as_int());
        pend_new_.clear();
        pend_back_.clear();
        pend_gone_.clear();
        // py: pend = data.get("pending") or ((), (), ()); a falsy value means "no pending"
        const Value* pend = data.find("pending");
        if (pend != nullptr && !pend->is_none() && pend->size() > 0) {
            const auto& it = pend->items();
            if (it.size() != 3) throw std::invalid_argument("lns.rebuild: pending needs 3 lists");
            std::vector<Mask>* dst[3] = {&pend_new_, &pend_back_, &pend_gone_};
            for (size_t i = 0; i < 3; ++i)
                for (const Value& v : it[i].items()) dst[i]->push_back(v.as_mask());
        }
    }

    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        (void)ctx;
        MoveResult r;
        const int64_t work0 = budget.used;
        // values = state.values()
        values_.clear();
        for (Slot s : st.sorted_values()) values_.push_back(st.mask(s));
        absorb(st, rng);
        rb::helpers_of(st, helpers_);
        const int64_t size0 = st.count();
        Value& trace = r.trace;
        trace["components"] = Value::list();
        trace["size_before"] = size0;
        if (helpers_.empty()) {
            trace["reason"] = Value::str("no_helpers");
            r.work = budget.used - work0;
            return r;
        }

        // ---- destroy
        int64_t per_victim = 0;
        const char* op = destroy(st, rng, per_victim);
        std::unordered_set<Mask, MaskHash> vset(victims_.begin(), victims_.end());
        kept_.clear();
        for (const Mask& v : values_)
            if (!vset.count(v)) kept_.push_back(v);
        trace["components"].append(Value::str(std::string("destroy.") + op));
        trace["op"] = Value::str(op);
        trace["k"] = static_cast<int64_t>(victims_.size());
        trace["victims"] = rb::clip_masks(victims_, limit_);

        // ---- bank
        cand_.clear();
        int64_t draws = draws_base_ + (draws_extra_ > 0 ? rng.randrange(draws_extra_) : 0);
        for (int64_t i = 0; i < draws; ++i) {
            const LnsRing* source = (!hot_.items.empty() && rng.random() < hot_frac_) ? &hot_ : &pool_;
            if (!source->items.empty()) cand_.push_back(source->draw(rng));
        }
        pop_ = kept_;
        if (pair_inputs_)
            for (int i = 0; i < st.n(); ++i) pop_.push_back(Mask::unit(i));
        const int64_t npop = static_cast<int64_t>(pop_.size());
        if (npop >= 2) {
            for (int64_t i = 0; i < draws; ++i) {
                const Mask& a = pop_[static_cast<size_t>(rng.randrange(npop))];
                const Mask& b = pop_[static_cast<size_t>(rng.randrange(npop))];
                cand_.push_back(a ^ b);
            }
        }
        const bool injected = std::string(op) != "small";
        if (injected) {
            inject(st, rng, per_victim);
            trace["components"].append(Value::str("inject"));
        }
        extras_.clear();
        for (const Mask& m : cand_)
            if (m.popcount() > 1 && !st.contains(m)) extras_.push_back(m);
        std::sort(extras_.begin(), extras_.end());
        extras_.erase(std::unique(extras_.begin(), extras_.end()), extras_.end());
        const bool use_deadline =
            strategy_ == "deadline" ||
            (strategy_ == "mixed" && std::string(op) != "big" && rng.random() < deadline_p_);
        if (use_deadline) rb::witness_recipes(st, incumbent_);
        {
            Value params = Value::dict();
            params["op"] = Value::str(op);
            params["k"] = static_cast<int64_t>(victims_.size());
            params["draws"] = draws;
            params["strategy"] = Value::str(strategy_);
            params["deadline"] = use_deadline;
            params["vic_cost"] = vic_cost_;
            params["extra_cost"] = extra_cost_;
            trace["params"] = params;
        }
        JournalRef journal = st.journal();
        // Inner journal over the bank: when the rebuild re-chooses exactly the old value set,
        // rolling the bank back is cheaper than retain() removing it again (py: bank_journal).
        JournalRef bank_journal = st.journal();
        for (const Mask& m : extras_) st.add(m);
        budget.tick(1 + static_cast<int64_t>(extras_.size()));
        trace["draws"] = draws;
        trace["extras"] = static_cast<int64_t>(extras_.size());
        trace["bank"] = static_cast<int64_t>(st.universe()) - st.n();
        trace["components"].append(Value::str("bank"));

        // cost = dict.fromkeys(extras, extra_cost); cost[v] = vic_cost for victims (slot-indexed)
        cost_.assign(st.slot_capacity(), 1.0);
        extra_mark_.assign(st.slot_capacity(), 0);
        for (const Mask& m : extras_) {
            Slot s = st.slot_of(m);
            if (s >= 0) {
                cost_[static_cast<size_t>(s)] = static_cast<double>(extra_cost_);
                extra_mark_[static_cast<size_t>(s)] = 1;
            }
        }
        for (const Mask& v : victims_) {
            Slot s = st.slot_of(v);
            if (s >= 0) cost_[static_cast<size_t>(s)] = static_cast<double>(vic_cost_);
        }

        // ---- rebuild
        bool have = false;
        const char* source = nullptr;
        chosen_.clear();
        if (strategy_ != "deadline") {
            have = rb::greedy(st, cost_, rng, noise_, chosen_);
            trace["components"].append(Value::str("rebuild.greedy"));
            trace["greedy_size"] = have ? Value(static_cast<int64_t>(chosen_.size())) : Value();
            source = "greedy";
        }
        if (use_deadline && !budget.exhausted()) {
            std::vector<const rb::Recipes*> incs{&incumbent_};
            if (have) {
                rb::recipes_within(st, chosen_, within_);
                incs.push_back(&within_);
            }
            rb::ReconStats stats;
            bool got = recon_.run(st, rng, beam_, budget, st.has_cap() ? st.cap() : -1, &cost_, incs, result_,
                                  stats);
            trace["components"].append(Value::str("rebuild.deadline"));
            trace["deadline_size"] = got ? Value(static_cast<int64_t>(result_.size())) : Value();
            trace["deadline"] = stats.to_value();
            if (got && (!have || result_.size() <= chosen_.size())) {
                chosen_.swap(result_);
                have = true;
                source = "deadline";
            }
        }
        if (!have) {
            st.rollback(journal);
            trace["reason"] = Value::str("rebuild_failed");
            r.work = budget.used - work0;
            return r;
        }
        // chosen == the old non-input value set (no bank value, same size): retain(chosen) would
        // only remove the bank again and leave U as before, so undo the bank instead.  The
        // kernel state is a function of U, so trim() then sees the same state either way.
        bool same = chosen_.size() == values_.size();
        if (same)
            for (Slot s : chosen_)
                if (extra_mark_[static_cast<size_t>(s)]) {
                    same = false;
                    break;
                }
        if (same) {
            st.rollback(bank_journal);
            st.trim();
        } else {
            st.commit(bank_journal);
            chosen_masks_.clear();
            for (Slot s : chosen_) chosen_masks_.push_back(st.mask(s));
            rb::commit_choice(st, chosen_masks_);
        }
        trace["rebuild"] = Value::str(source);

        // ---- peel a near miss once per distinct set
        const int64_t size1 = st.count();
        if (peel_ && size0 < size1 && size1 <= size0 + peel_window_) {
            int64_t h = rb::py_hash_key(st);
            if (!peel_seen_.count(h)) {
                if (static_cast<int64_t>(peel_seen_.size()) >= peel_seen_max_) peel_seen_.clear();
                peel_seen_.insert(h);
                const int64_t work = static_cast<int64_t>(
                    peel_passes_ * static_cast<double>(static_cast<int64_t>(st.universe()) - st.n()));
                Budget peel_budget = budget.child(true, work);
                st.peel(rng, &peel_budget);
                budget.tick(peel_budget.used);
                trace["components"].append(Value::str("peel"));
                trace["peeled"] = size1 - st.count();
            }
        }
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
        // pending = (after - before, after - kept, before - after), each sorted
        pend_new_ = added;
        pend_back_ = added;
        for (const Mask& v : victims_)
            if (st.contains(v)) pend_back_.push_back(v);
        std::sort(pend_back_.begin(), pend_back_.end());
        pend_back_.erase(std::unique(pend_back_.begin(), pend_back_.end()), pend_back_.end());
        pend_gone_ = removed;
        r.has_journal = true;
        r.journal = journal;
        r.work = budget.used - work0;
        return r;
    }

private:
    // py _absorb(state, values, rng)
    void absorb(const ValueSet& st, PyRandom& rng) {
        if (!pend_new_.empty() || !pend_back_.empty() || !pend_gone_.empty()) {
            bool keep = true;
            for (const Mask& v : pend_new_)
                if (!st.contains(v)) {
                    keep = false;
                    break;
                }
            if (keep)
                for (const Mask& v : pend_gone_)
                    if (st.contains(v)) {
                        keep = false;
                        break;
                    }
            if (keep) {
                for (const Mask& v : pend_new_) pool_.add(v);
                for (const Mask& v : pend_back_) hot_.add(v);
            }
            pend_new_.clear();
            pend_back_.clear();
            pend_gone_.clear();
        }
        if (pool_.items.empty()) {
            for (const Mask& v : values_) pool_.add(v);
            const int64_t n = static_cast<int64_t>(values_.size());
            if (n >= 2) {
                for (int64_t i = 0; i < pool_init_; ++i) {
                    const Mask& a = values_[static_cast<size_t>(rng.randrange(n))];
                    const Mask& b = values_[static_cast<size_t>(rng.randrange(n))];
                    Mask m = a ^ b;
                    if (m.popcount() > 1) pool_.add(m);
                }
            }
        }
    }

    // py _destroy: fills victims_, returns the operator name
    const char* destroy(const ValueSet& st, PyRandom& rng, int64_t& per_victim) {
        static const char* kOps[3] = {"small", "cone", "big"};
        const int64_t n = static_cast<int64_t>(helpers_.size());
        double r = rng.random() * op_total_;
        const char* op = kOps[2];
        for (int i = 0; i < 3; ++i) {
            if (r < op_w_[i]) {
                op = kOps[i];
                break;
            }
            r -= op_w_[i];
        }
        if (op == kOps[0]) {
            double q = rng.random() * small_total_;
            int64_t k = static_cast<int64_t>(small_p_.size());
            for (size_t i = 0; i < small_p_.size(); ++i) {
                if (q < small_p_[i]) {
                    k = static_cast<int64_t>(i) + 1;
                    break;
                }
                q -= small_p_[i];
            }
            victims_ = rng.sample(helpers_, static_cast<size_t>(std::min(k, n)));
            per_victim = 0;
            return op;
        }
        if (op == kOps[1]) {
            int64_t k = std::min(n, rng.randint(cone_.first, cone_.second));
            cone_pick(st, rng, k);
            per_victim = inject_cone_;
            return op;
        }
        int64_t k = std::min(n, rng.randint(big_.first, big_.second));
        victims_ = rng.sample(helpers_, static_cast<size_t>(k));
        per_victim = inject_big_;
        return op;
    }

    // py cone_pick(state, helpers, rng, k)
    void cone_pick(const ValueSet& st, PyRandom& rng, int64_t k) {
        victims_.clear();
        Mask seed = rng.choice(helpers_);
        victims_.push_back(seed);
        std::unordered_set<Mask, MaskHash> vs{seed};
        std::vector<Mask> cand;
        while (static_cast<int64_t>(victims_.size()) < k) {
            cand.clear();
            for (const Mask& u : victims_) {
                Slot us = st.slot_of(u);
                Slot a = st.par(us);
                if (a >= 0) {
                    const Slot ps[2] = {a, st.par_other(us)};
                    for (Slot p : ps) {
                        const Mask& pm = st.mask(p);
                        if (st.is_input(p) || st.is_target(p) || vs.count(pm)) continue;
                        bool all = true;
                        for (Slot c : st.kids(p))
                            if (!vs.count(st.mask(c))) {
                                all = false;
                                break;
                            }
                        if (all) cand.push_back(pm);
                    }
                }
                for (Slot c : st.kids(us)) {
                    if (!st.is_target(c) && !vs.count(st.mask(c))) cand.push_back(st.mask(c));
                }
            }
            if (cand.empty()) break;
            std::sort(cand.begin(), cand.end());
            cand.erase(std::unique(cand.begin(), cand.end()), cand.end());
            Mask x = rng.choice(cand);
            victims_.push_back(x);
            vs.insert(x);
        }
    }

    // py inject(victims, kept, inputs, rng, per_victim, per_input), appended to cand_
    void inject(const ValueSet& st, PyRandom& rng, int64_t per_victim) {
        const int64_t nk = static_cast<int64_t>(kept_.size());
        const int64_t ni = st.n();
        for (const Mask& v : victims_) {
            if (nk) {
                for (int64_t i = 0; i < per_victim; ++i)
                    cand_.push_back(v ^ kept_[static_cast<size_t>(rng.randrange(nk))]);
            }
            for (int64_t i = 0; i < inject_inputs_; ++i)
                cand_.push_back(v ^ Mask::unit(static_cast<int>(rng.randrange(ni))));
        }
        for (size_t i = 0; i < victims_.size(); ++i)
            for (size_t j = i + 1; j < victims_.size(); ++j) cand_.push_back(victims_[i] ^ victims_[j]);
    }

    // knobs
    double op_w_[3];
    double op_total_ = 0.0, small_total_ = 0.0;
    std::vector<double> small_p_;
    std::pair<int64_t, int64_t> cone_, big_;
    int64_t inject_cone_, inject_big_, inject_inputs_;
    int64_t draws_base_, draws_extra_;
    bool pair_inputs_;
    double hot_frac_;
    int64_t extra_cost_, vic_cost_;
    std::string strategy_;
    double deadline_p_;
    bool peel_;
    int64_t peel_window_;
    double peel_passes_;
    int64_t pool_init_, peel_seen_max_;
    double noise_;
    rb::DeadlineParams beam_;
    int64_t limit_;
    // memory
    LnsRing pool_, hot_;
    std::unordered_set<int64_t> peel_seen_;
    std::vector<Mask> pend_new_, pend_back_, pend_gone_;
    // scratch
    rb::Reconstructor recon_;
    std::vector<Mask> values_, helpers_, victims_, kept_, pop_, cand_, extras_, chosen_masks_;
    std::vector<Slot> chosen_, result_;
    std::vector<double> cost_;
    std::vector<uint8_t> extra_mark_;
    rb::Recipes incumbent_, within_;
};

}  // namespace

std::unique_ptr<NativeMove> make_lns_rebuild(const Params& p) {
    return std::unique_ptr<NativeMove>(new LNSRebuildN(p));
}

}  // namespace xf
