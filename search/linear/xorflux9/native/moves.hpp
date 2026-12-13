// moves.hpp -- how a native move body plugs into the engine (see native/README.md).
//
// A native move is the C++ twin of a registered Python move (same name).  On the native
// backend the engine calls it instead of the Python ``propose``; everything else about the
// move (knob sections, scheduler weights, applicable(), the Python class itself) stays in
// Python.  Contract E2: given the same state, settings, memory, budget and RNG state, the native
// body returns the same trace (keys, values, key order), the same work and leaves the same state
// as the Python body.
//
// To add one:
//   1. write ``native/moves_<family>.cpp`` with a factory
//        std::unique_ptr<NativeMove> make_my_move(const Params& p);
//      returning a subclass of NativeMove (or make_function_move<&my_fn>(p) for a stateless
//      function  MoveResult my_fn(ValueSet&, PyRandom&, Budget&, const Params&, const MoveContextN&));
//   2. add one line ``{"walk.remove1", &make_my_move},`` to kMoveTable in moves_registry.cpp.
// build.py compiles every native/*.cpp, so nothing else changes.
#pragma once

#include <memory>
#include <stdexcept>
#include <string>
#include <utility>

#include "budget.hpp"
#include "kernel.hpp"
#include "pyrandom.hpp"
#include "trace.hpp"

namespace xf {

// What a move may read besides state, RNG and budget (Python MoveContext.phase / best_key).
struct MoveContextN {
    std::string phase;  // "burst", "plateau", "repair"
    Value best_key;     // ctx.best_key as a list (objective key of the chain best)
};

// Python ``Proposal`` (or None).
struct MoveResult {
    bool none = false;           // propose() returned None; the state must be untouched
    bool has_journal = false;    // false: Proposal(journal=None), the state is untouched
    JournalRef journal{};        // the move's open journal holding its edits (left open)
    Value trace = Value::dict();
    int64_t work = 0;            // Python: budget.used - work0
    bool deterministic = true;   // false when a wall-clock deadline shaped the result
};

// Configuration handed to a factory once per move instance:
//   settings  {"moves.walk.repair.top_k": 16, ...}  (Settings.values, every knob of the run)
//   objective {"kind", "depth_cap", "gate_limit", "soft_depth_slack", "search_cap"}
//   target    {"name", "n_inputs", "rows"}
// Parse what you need into your own struct in the factory; never look keys up per proposal.
class Params {
public:
    Params() : v_(Value::dict()) {}
    explicit Params(Value v) : v_(std::move(v)) {}
    const Value& raw() const { return v_; }
    const Value& section(const char* name) const {
        const Value* s = v_.find(name);
        static const Value empty = Value::dict();
        return s ? *s : empty;
    }
    const Value& settings() const { return section("settings"); }
    const Value& objective() const { return section("objective"); }
    const Value& target() const { return section("target"); }
    // settings.values[key]; throws std::invalid_argument when missing
    const Value& setting(const std::string& key) const {
        const Value* v = settings().find(key);
        if (v == nullptr) throw std::invalid_argument("native move: missing setting " + key);
        return *v;
    }
    const Value* find_setting(const std::string& key) const { return settings().find(key); }
    int64_t get_int(const std::string& key) const { return setting(key).as_int(); }
    double get_double(const std::string& key) const { return setting(key).as_double(); }
    bool get_bool(const std::string& key) const { return setting(key).as_bool(); }
    const std::string& get_str(const std::string& key) const { return setting(key).as_str(); }
    int64_t get_int(const std::string& key, int64_t dflt) const {
        const Value* v = find_setting(key);
        return (v == nullptr || v->is_none()) ? dflt : v->as_int();
    }

private:
    Value v_;
};

class NativeMove {
public:
    virtual ~NativeMove() = default;
    // Python Move.propose(ctx): edit ``st`` inside a journal you open (leave it open in the
    // result) or leave it untouched.  ``rng`` is the proposal RNG (already seeded), ``budget``
    // the proposal budget (mirrored back to the Python Budget afterwards).
    virtual MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) = 0;
    // Python Move.state() / load_state(): the move memory, in exactly the Python format.
    virtual Value memory() const { return Value::dict(); }
    virtual void load_memory(const Value& data) { (void)data; }
};

using MoveFactory = std::unique_ptr<NativeMove> (*)(const Params& params);
using MoveFn = MoveResult (*)(ValueSet&, PyRandom&, Budget&, const Params&, const MoveContextN&);

struct MoveRegistration {
    const char* name;  // the Python move name, e.g. "walk.remove1"
    MoveFactory make;
};

// moves_registry.cpp
extern const MoveRegistration kMoveTable[];
extern const size_t kMoveTableSize;

// Stateless function moves.
template <MoveFn F>
class FunctionMove : public NativeMove {
public:
    explicit FunctionMove(const Params& p) : params_(p) {}
    MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget, const MoveContextN& ctx) override {
        return F(st, rng, budget, params_, ctx);
    }

private:
    Params params_;
};

template <MoveFn F>
std::unique_ptr<NativeMove> make_function_move(const Params& p) {
    return std::unique_ptr<NativeMove>(new FunctionMove<F>(p));
}

}  // namespace xf
