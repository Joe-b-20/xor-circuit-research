// moves_common.hpp -- helpers shared by native move bodies (exact twins of moves/rebuild.py).
//
//   Python (moves/rebuild.py)              C++ (namespace xf::mc)
//   trace_limit(settings)                  trace_limit(params)
//   clip(values, limit)                    clip(values, limit)          -> Value list (sorted, clipped)
//   diff_fields(added, removed, limit)     diff_fields(trace, added, removed, limit)  (trace.update)
//   helpers_of(state)                      helpers_of(st, out)          ascending masks
//                                          helpers_unsorted(st, out) + choice_sorted /
//                                          sample_sorted: the same draws without the sort
//   local_peel(state, w)                   local_peel(st, w, scratch)   -> dropped count
//   hash(state.key())                      key_hash(st)                 CPython's frozenset hash
//
// Also: py_int(Value) (Python ``int(x)`` of a knob value), py_int_hash (CPython ``hash`` of a
// non-negative int).
#pragma once

#include <algorithm>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <vector>

#include "kernel.hpp"
#include "moves.hpp"
#include "trace.hpp"

namespace xf {
namespace mc {

// ``int(x)`` of a knob value (ints stay, floats truncate toward zero, bools are 0/1).
inline int64_t py_int(const Value& v) {
    if (v.kind() == Value::Double) return static_cast<int64_t>(v.as_double());
    return v.as_int();
}

// ``telemetry.trace_values_max`` (16 when the setting is missing or None).
inline int64_t trace_limit(const Params& p) {
    const Value* v = p.find_setting("telemetry.trace_values_max");
    if (v == nullptr || v->is_none()) return 16;
    return py_int(*v);
}

// clip(values, limit): sorted, at most ``limit`` values (``values`` is sorted in place).
inline Value clip(std::vector<Mask>& values, int64_t limit) {
    std::sort(values.begin(), values.end());
    Value out = Value::list();
    // Python: out[:limit] if len(out) > limit else out (a negative limit drops from the end)
    const int64_t len = static_cast<int64_t>(values.size());
    int64_t keep = len;
    if (len > limit) keep = limit >= 0 ? limit : std::max<int64_t>(0, len + limit);
    const size_t n = static_cast<size_t>(keep);
    out.items().reserve(n);
    for (size_t i = 0; i < n; ++i) out.append(Value::mask(values[i]));
    return out;
}

// trace.update(diff_fields(added, removed, limit)): keys removed, added, n_removed, n_added.
inline void diff_fields(Value& trace, std::vector<Mask>& added, std::vector<Mask>& removed, int64_t limit) {
    trace["removed"] = clip(removed, limit);
    trace["added"] = clip(added, limit);
    trace["n_removed"] = static_cast<int64_t>(removed.size());
    trace["n_added"] = static_cast<int64_t>(added.size());
}

// helpers_of(state): sorted non-input, non-target values of U (stuck ones included).
inline void helpers_of(const ValueSet& st, std::vector<Mask>& out) {
    out.clear();
    for (Slot s : st.sorted_values())
        if (!st.is_target(s)) out.push_back(st.mask(s));
}

// The same values as helpers_of, in unspecified order (O(|U|), no sort).
inline void helpers_unsorted(const ValueSet& st, std::vector<Mask>& out) {
    out.clear();
    for (Slot s : st.alive_slots())
        if (!st.is_input(s) && !st.is_target(s)) out.push_back(st.mask(s));
}

// rng.choice(sorted(values)) without sorting: the draw depends only on len(values), then the
// k-th smallest is selected in O(len).  ``values`` is reordered.
inline Mask choice_sorted(PyRandom& rng, std::vector<Mask>& values) {
    if (values.empty()) throw std::out_of_range("choice from an empty sequence");
    const size_t k = static_cast<size_t>(rng.randbelow(static_cast<uint64_t>(values.size())));
    std::nth_element(values.begin(), values.begin() + static_cast<long>(k), values.end());
    return values[k];
}

// rng.sample(sorted(values), k) without sorting: the indices drawn depend only on len(values)
// (sampled from range(len) exactly as from the list), then those order statistics are selected.
// ``values`` is reordered; ``idx``/``ranks`` are scratch.
inline void sample_sorted(PyRandom& rng, std::vector<Mask>& values, size_t k, std::vector<size_t>& idx,
                          std::vector<size_t>& ranks, std::vector<Mask>& out) {
    const size_t n = values.size();
    idx.resize(n);
    for (size_t i = 0; i < n; ++i) idx[i] = i;
    std::vector<size_t> pick = rng.sample(idx, k);
    out.clear();
    if (pick.empty()) return;
    if (k * 8 >= n) {
        std::sort(values.begin(), values.end());
    } else {
        ranks.assign(pick.begin(), pick.end());
        std::sort(ranks.begin(), ranks.end());
        size_t lo = 0;
        for (size_t r : ranks) {
            std::nth_element(values.begin() + static_cast<long>(lo), values.begin() + static_cast<long>(r),
                             values.end());
            lo = r + 1;
        }
    }
    for (size_t j : pick) out.push_back(values[j]);
}

// local_peel(state, w): drop witness operands made redundant by w; returns how many went.
// ``parts`` / ``cand`` are caller scratch.
inline int64_t local_peel(ValueSet& st, const Mask& w, std::vector<Mask>& parts, std::vector<Mask>& cand) {
    Slot ws = st.slot_of(w);
    if (ws < 0 || st.degree(ws) == 0) return 0;  // tri.get(w) is None or empty
    parts.clear();
    st.for_each_recipe(ws, [&](Slot x, Slot y) {
        parts.push_back(st.mask(x));
        parts.push_back(st.mask(y));
    });
    std::sort(parts.begin(), parts.end());  // sorted(partners): every member once
    cand.clear();
    for (const Mask& x : parts) {
        const Mask vs[2] = {x, w ^ x};
        for (const Mask& v : vs) {
            Slot s = st.slot_of(v);
            if (s < 0) continue;
            Slot a = st.par(s);  // par.get(v): None for inputs and stuck values
            if (a < 0) continue;
            const Slot ps[2] = {a, st.par_other(s)};
            for (Slot ps_ : ps) {
                const Mask& p = st.mask(ps_);
                if (p != w && !st.is_input(ps_) && !st.is_target(ps_)) {
                    // dict.fromkeys(cand): first occurrence order, no repeats
                    if (std::find(cand.begin(), cand.end(), p) == cand.end()) cand.push_back(p);
                }
            }
        }
    }
    int64_t dropped = 0;
    for (const Mask& p : cand) {
        Slot ps = st.slot_of(p);
        if (ps < 0 || st.strands(ps, 1)) continue;
        UndoRef u = st.remove(&p, 1);
        if (!st.undo_stuck_has_target(u)) {
            ++dropped;
        } else {
            st.restore(u);  // p is still needed: exact inverse of that remove
        }
    }
    return dropped;
}

// CPython hash() of a non-negative int: value mod 2**61 - 1.
inline uint64_t py_int_hash(const Mask& m) {
    const uint64_t P = (uint64_t(1) << 61) - 1;
    uint64_t acc = 0;
    for (int i = kWords - 1; i >= 0; --i) {
        // acc = (acc * 2**64 + w) mod P, and 2**64 == 8 (mod P); t < 2**68, and
        // t == (t >> 61) + (t & P) (mod P) since 2**61 == 1
        unsigned __int128 t = static_cast<unsigned __int128>(acc) * 8u + m.w[i];
        uint64_t r = static_cast<uint64_t>(t & P) + static_cast<uint64_t>(t >> 61);
        while (r >= P) r -= P;
        acc = r;
    }
    return acc;
}

inline uint64_t py_shuffle_bits(uint64_t h) { return ((h ^ 89869747ull) ^ (h << 16)) * 3644798167ull; }

// hash(state.key()) exactly as CPython 3.12's frozenset_hash computes it for the frozenset of
// the non-input values of U (Objects/setobject.c: xor of shuffled entry hashes, size term,
// dispersion; independent of the table layout).
inline int64_t key_hash(const ValueSet& st) {
    uint64_t hash = 0;
    size_t n = 0;
    for (Slot s : st.alive_slots()) {
        if (st.is_input(s)) continue;
        hash ^= py_shuffle_bits(py_int_hash(st.mask(s)));
        ++n;
    }
    hash ^= (static_cast<uint64_t>(n) + 1) * 1927868237ull;
    hash ^= (hash >> 11) ^ (hash >> 25);
    hash = hash * 69069u + 907133923ull;
    if (hash == ~uint64_t(0)) hash = 590923713ull;
    return static_cast<int64_t>(hash);
}

}  // namespace mc
}  // namespace xf
