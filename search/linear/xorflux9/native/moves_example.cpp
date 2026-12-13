// moves_example.cpp -- a trivial native move that exercises the scaffold end to end.
//
// "native.example_drop" (no Python move of that name exists, so the engine never schedules it;
// tests/test_native_kernel.py calls it directly and compares it with its Python twin):
//   pick a helper uniformly (rng.choice over the sorted helpers), remove it inside a journal; if
//   a target is left stuck, roll back and return Proposal(journal=None, reason="needed"); else
//   trim and return the journal.  One work unit per proposal.  Memory: how many drops it made
//   ({"drops": k}), to show the memory round trip.
//
// Python twin:
//   def propose(ctx):
//       st, rng, budget = ctx.state, ctx.rng, ctx.budget
//       work0 = budget.used
//       helpers = sorted(set(st.values()) - st.tset)
//       trace = {"components": ["drop"], "size_before": st.count()}
//       if not helpers:
//           trace["reason"] = "no_helpers"; return Proposal(name, None, trace, budget.used - work0)
//       v = rng.choice(helpers); budget.tick()
//       trace["victim"] = v
//       j = st.journal(); u = st.remove((v,))
//       if not st.tset.isdisjoint(u.stuck):
//           st.rollback(j); trace["reason"] = "needed"
//           return Proposal(name, None, trace, budget.used - work0)
//       st.trim(); self.drops += 1
//       added, removed = j.changes()
//       trace["components"] += ["trim"]
//       trace.update(removed=removed, added=added, size_after=st.count())
//       return Proposal(name, j, trace, budget.used - work0)
#include <memory>
#include <vector>

#include "moves.hpp"

namespace xf {

namespace {

class ExampleDrop : public NativeMove {
public:
    explicit ExampleDrop(const Params& p) : limit_(p.get_int("telemetry.trace_values_max", 16)) {}

    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        (void)ctx;
        MoveResult r;
        const int64_t work0 = budget.used;
        Value& trace = r.trace;
        trace["components"] = Value::list({Value::str("drop")});
        trace["size_before"] = st.count();
        std::vector<Mask> helpers;
        for (Slot s : st.sorted_values())
            if (!st.is_target(s)) helpers.push_back(st.mask(s));
        if (helpers.empty()) {
            trace["reason"] = Value::str("no_helpers");
            r.work = budget.used - work0;
            return r;
        }
        Mask v = rng.choice(helpers);
        budget.tick();
        trace["victim"] = Value::mask(v);
        JournalRef j = st.journal();
        UndoRef u = st.remove(&v, 1);
        if (st.undo_stuck_has_target(u)) {
            st.rollback(j);
            trace["reason"] = Value::str("needed");
            r.work = budget.used - work0;
            return r;
        }
        st.trim();
        ++drops_;
        std::vector<Mask> added, removed;
        st.journal_changes(j, added, removed);
        trace["components"].append(Value::str("trim"));
        Value rem = Value::list(), add = Value::list();
        for (const Mask& m : removed)
            if (static_cast<int64_t>(rem.size()) < limit_) rem.append(Value::mask(m));
        for (const Mask& m : added)
            if (static_cast<int64_t>(add.size()) < limit_) add.append(Value::mask(m));
        trace["removed"] = rem;
        trace["added"] = add;
        trace["size_after"] = st.count();
        r.has_journal = true;
        r.journal = j;
        r.work = budget.used - work0;
        return r;
    }

    Value memory() const override {
        Value m = Value::dict();
        if (drops_) m["drops"] = drops_;
        return m;
    }
    void load_memory(const Value& data) override {
        const Value* d = data.find("drops");
        drops_ = d ? d->as_int() : 0;
    }

private:
    int64_t limit_;
    int64_t drops_ = 0;
};

}  // namespace

std::unique_ptr<NativeMove> make_example_drop(const Params& p) {
    return std::unique_ptr<NativeMove>(new ExampleDrop(p));
}

}  // namespace xf
