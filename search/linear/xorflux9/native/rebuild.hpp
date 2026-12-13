// rebuild.hpp -- native twin of moves/rebuild.py: the greedy extract wrapper, the deadline-aware
// beam ``reconstruct`` and the shared helpers used by the LNS and depth-repair bodies.
//
// Contract E2: every function here returns exactly what its Python twin returns for the same
// state, RNG state, budget and arguments, consumes the same random numbers in the same order and
// ticks the budget by the same amounts.  Python dicts/sets are mapped to slot-indexed scratch
// arrays (the state does not change during a reconstruct, so slots are stable); every place where
// the Python iteration order can influence a result is replicated in the same order (see the
// comments at each site), the others are order-free by construction.
//
// CPython emulations (exact):
//   py_hash_mask(m)          hash(int(m))                 (m mod 2**61 - 1)
//   py_hash_tuple3(a, b, c)  hash((a, b, c)) from the three item hashes (3.8+ xxHash tuple hash)
//   py_hash_frozenset(hs)    hash(frozenset(S)) from the item hashes of S
//   py_sum(xs)               builtin sum(xs) of floats from the int start 0 (3.12 Neumaier)
// The beam signature set (``seen``) and the LNS ``peel_seen`` memory depend on these values.
#pragma once

#include <cmath>
#include <cstdint>
#include <memory>
#include <unordered_set>
#include <utility>
#include <vector>

#include "budget.hpp"
#include "kernel.hpp"
#include "pyrandom.hpp"
#include "trace.hpp"

namespace xf {
namespace rb {

// ------------------------------------------------------------------------------ CPython hashes
inline uint64_t py_hash_mask(const Mask& m) {
    constexpr uint64_t P = (uint64_t(1) << 61) - 1;
    unsigned __int128 r = 0;
    for (int i = kWords - 1; i >= 0; --i) {
        r = ((r << 64) | m.w[i]) % P;
    }
    return static_cast<uint64_t>(r);
}

inline uint64_t py_hash_int(int64_t x) {
    constexpr int64_t P = (int64_t(1) << 61) - 1;
    if (x >= 0) return static_cast<uint64_t>(x % P);
    int64_t r = -((-x) % P);
    if (r == -1) r = -2;
    return static_cast<uint64_t>(r);
}

inline uint64_t py_hash_tuple3(uint64_t h0, uint64_t h1, uint64_t h2) {
    const uint64_t P1 = 11400714785074694791ULL, P2 = 14029467366897019727ULL,
                   P5 = 2870177450012600261ULL;
    uint64_t acc = P5;
    const uint64_t lanes[3] = {h0, h1, h2};
    for (uint64_t lane : lanes) {
        acc += lane * P2;
        acc = (acc << 31) | (acc >> 33);
        acc *= P1;
    }
    acc += uint64_t(3) ^ (P5 ^ 3527539ULL);
    if (acc == ~uint64_t(0)) return 1546275796ULL;
    return acc;
}

inline uint64_t py_shuffle_bits(uint64_t h) { return ((h ^ 89869747ULL) ^ (h << 16)) * 3644798167ULL; }

// hash(frozenset) given the XOR of py_shuffle_bits over the item hashes and the item count.
inline int64_t py_hash_frozenset_finish(uint64_t xored, size_t n) {
    uint64_t h = xored;
    h ^= (static_cast<uint64_t>(n) + 1) * 1927868237ULL;
    h ^= (h >> 11) ^ (h >> 25);
    h = h * 69069U + 907133923ULL;
    if (h == ~uint64_t(0)) h = 590923713ULL;
    return static_cast<int64_t>(h);
}

// hash(state.key()): frozenset of the non-input values of U.
inline int64_t py_hash_key(const ValueSet& st) {
    uint64_t x = 0;
    size_t n = 0;
    for (Slot s : st.alive_slots()) {
        if (st.is_input(s)) continue;
        x ^= py_shuffle_bits(py_hash_mask(st.mask(s)));
        ++n;
    }
    return py_hash_frozenset_finish(x, n);
}

// builtin sum() of a float sequence (start 0): 0 + x0 is x0, then Neumaier compensation.
inline double py_sum(const std::vector<double>& xs) {
    if (xs.empty()) return 0.0;  // int 0 in Python; only ever multiplied or compared
    double f = xs[0];
    double c = 0.0;
    for (size_t i = 1; i < xs.size(); ++i) {
        double x = xs[i];
        double t = f + x;
        if (std::fabs(f) >= std::fabs(x)) {
            c += (f - t) + x;
        } else {
            c += (x - t) + f;
        }
        f = t;
    }
    if (c != 0.0 && std::isfinite(c)) f += c;
    return f;
}

// --------------------------------------------------------------------------- slot scratch maps
// Slot-indexed map with O(1) clear (epoch stamps).
template <class T>
class SlotMap {
public:
    void reset(size_t n) {
        if (val_.size() < n) {
            val_.resize(n);
            st_.resize(n, 0u);
        }
        if (++ep_ == 0) {
            std::fill(st_.begin(), st_.end(), 0u);
            ep_ = 1;
        }
    }
    bool has(Slot s) const { return st_[static_cast<size_t>(s)] == ep_; }
    const T& at(Slot s) const { return val_[static_cast<size_t>(s)]; }
    T get(Slot s, T dflt) const { return has(s) ? val_[static_cast<size_t>(s)] : dflt; }
    void set(Slot s, T v) {
        st_[static_cast<size_t>(s)] = ep_;
        val_[static_cast<size_t>(s)] = v;
    }
    void erase(Slot s) { st_[static_cast<size_t>(s)] = 0u; }

private:
    std::vector<T> val_;
    std::vector<uint32_t> st_;
    uint32_t ep_ = 1;
};

using Recipes = std::vector<std::pair<Slot, Slot>>;  // Python {v: a}, as (slot v, slot a)

// ------------------------------------------------------------------------------ shared helpers
// clip(values, limit): sorted, at most ``limit`` values, as a trace list.
Value clip_masks(std::vector<Mask> values, int64_t limit);
// diff_fields(added, removed, limit): {"removed", "added", "n_removed", "n_added"} into ``trace``.
void diff_fields_into(Value& trace, const std::vector<Mask>& added, const std::vector<Mask>& removed,
                      int64_t limit);
// helpers_of(state): sorted non-input, non-target values.
void helpers_of(const ValueSet& st, std::vector<Mask>& out);
// commit_choice(state, chosen): retain(chosen) then trim() (a journal must be open).
void commit_choice(ValueSet& st, const std::vector<Mask>& chosen);
// recipes_within(state, chosen) over the chosen slots.
void recipes_within(const ValueSet& st, const std::vector<Slot>& chosen, Recipes& out);
// witness_recipes(state): {v: par[v] for v in live()}.
void witness_recipes(const ValueSet& st, Recipes& out);
// min_depth(rows) of core/target.py over the state's targets.
int min_depth_of(const ValueSet& st);

// greedy(state, cost, rng, noise): kernel extract; ``cost`` is slot-indexed (cost.get(v, 1)).
inline bool greedy(ValueSet& st, const std::vector<double>& cost, PyRandom& rng, double noise,
                   std::vector<Slot>& out) {
    return st.extract([&cost](Slot s) { return cost[static_cast<size_t>(s)]; }, rng, noise, out);
}

// ------------------------------------------------------------------------------ deadline beam
struct DeadlineParams {
    int64_t beam_width = 6;
    int64_t max_states = 800;
    double lookahead = 0.45;
    int64_t complete_head = 4;
    int64_t complete_every = 6;
};

// Beam stats (Python ``stats`` dict, same keys and order).
struct ReconStats {
    int64_t states = 0, completions = 0, improving = 0;
    bool has_baseline = false;
    int64_t baseline = 0;
    bool has_gates = false;
    int64_t gates = 0;
    bool state_limit = false, budget_hit = false;
    Value to_value() const;
};

// The reconstruct engine; keeps its scratch between calls (one per move instance).
class Reconstructor {
public:
    // reconstruct(state, rng, params, budget, cap, preferred, incumbents).  ``cap`` < 0 means None.
    // ``pref``: slot-indexed ranking costs (size >= slot capacity) or nullptr for None.
    // Returns false (out empty) when Python returns (None, stats); else ``out`` = the chosen
    // value set (slots, unordered).
    bool run(ValueSet& st, PyRandom& rng, const DeadlineParams& params, Budget& budget, int cap,
             const std::vector<double>* pref, const std::vector<const Recipes*>& incumbents,
             std::vector<Slot>& out, ReconStats& stats);

private:
    struct Result {
        int64_t count = 0;
        int64_t depth = 0;
        Recipes rec;
    };
    struct Completer {
        // default layer: inc (slot -> slot, -1 none; empty vector = None) over the kernel witness
        std::vector<Slot> inc;
        bool has_inc = false;
        std::vector<int32_t> ref;
        int64_t count = 0;
        bool valid = true;
    };
    struct Branch {
        Recipes chosen;                               // insertion order
        std::vector<std::pair<Slot, int32_t>> needed;  // unordered (never iterated in Python)
        std::vector<std::pair<Slot, int32_t>> mc;      // unordered (sums / membership / min only)
        uint64_t sig = 0;
        int64_t mcsum = 0;
        double prefsum = 0.0;
    };
    struct Child {
        double s0;
        int64_t s1;
        double s2;
        double s3;
        size_t parent;
        Slot value, x;
        uint32_t nmod0, nmod1;  // final needed values of changed slots: nmods_[nmod0..nmod1)
        uint32_t mmod0, mmod1;  // mc updates in order: mmods_[mmod0..mmod1)
        uint64_t sig;
        int64_t mcsum;
        double prefsum;
    };

    ValueSet* st_ = nullptr;
    std::vector<Slot> targets_;
    int64_t deadline_ = 0;
    const std::vector<double>* pref_ = nullptr;
    size_t cap_slots_ = 0;

    // alternatives cache
    SlotMap<std::pair<uint32_t, uint32_t>> alts_idx_;
    std::vector<std::pair<Slot, Slot>> alts_pool_;

    // branch scratch
    SlotMap<Slot> ch_;        // chosen (of the branch being expanded, plus the child's entry)
    SlotMap<int32_t> nd_;     // needed
    SlotMap<int32_t> mcm_;    // mc
    size_t nd_size_ = 0;
    std::vector<std::pair<Slot, int32_t>> nd_undo_;  // (slot, previous value or INT32_MIN)
    std::vector<std::pair<Slot, int32_t>> mc_undo_;
    std::vector<Slot> nd_changed_;  // slots changed by the current child (first change only)
    SlotMap<int32_t> nd_chg_mark_;

    // evaluate scratch
    SlotMap<int32_t> dep_;
    SlotMap<Slot> rec_;
    SlotMap<uint8_t> grey_;
    std::vector<Slot> stack_;
    // completer scratch
    SlotMap<int32_t> delta_;
    SlotMap<Slot> counted_;
    std::vector<Slot> cstack_;
    // reaches scratch
    SlotMap<uint8_t> seen_r_;
    // incumbent lookup
    std::vector<Slot> incarr_;

    std::vector<Child> children_;
    std::vector<std::pair<Slot, int32_t>> nmods_;
    std::vector<std::pair<Slot, int32_t>> mmods_;
    std::vector<std::pair<Slot, Slot>> choices_;
    std::vector<std::pair<std::pair<int64_t, double>, int32_t>> keys_;
    std::vector<std::pair<Slot, int32_t>> changed_;  // (p, prev or INT32_MIN)
    std::vector<Slot> touch_;
    std::vector<Slot> queue_;
    SlotMap<int32_t> pos_;

    const std::vector<std::pair<Slot, Slot>>& alts_range(Slot m, uint32_t& b, uint32_t& e);
    bool mincost(Slot m, int32_t& out);
    double pref_of(Slot m) const { return pref_ == nullptr ? 1.0 : (*pref_)[static_cast<size_t>(m)]; }
    Slot default_of(const Completer& c, Slot x) const {
        if (c.has_inc) {
            Slot a = c.inc[static_cast<size_t>(x)];
            if (a >= 0) return a;
        }
        return st_->par(x);
    }
    // _evaluate(targets, chosen (ch_ when use_chosen), inc, base, iset, deadline)
    bool evaluate(bool use_chosen, const Slot* inc, Result& out);
    void build_completer(Completer& c, const Recipes* inc);
    // count_with(chosen) over ch_ with the insertion order ``order`` (+ the extra entry)
    bool count_with(const Completer& c, const Recipes& order, Slot xv, Slot xa, int64_t& n);
    bool two_cycle(const Completer& c, const Recipes& order, Slot xv, Slot xa);
    bool reaches(Slot x, Slot y, Slot goal);
};

}  // namespace rb
}  // namespace xf
