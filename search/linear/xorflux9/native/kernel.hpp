// kernel.hpp -- the native value-set kernel: an exact port of core/valueset.py's ValueSet.
//
// Contract (V9-ARCHITECTURE.md E1): every observable equals the Python ValueSet's for any
// operation sequence: levels, canonical witness parents (par[v] = min operand over the
// recipes achieving level[v]), witness children, triple partners, U, ok/depth/count/size,
// live/gates, Undo.removed/stuck, Journal.changes, repair enumerations, unlocks, strands,
// extract and peel (including the random numbers they consume).  All of these are functions
// of (U, cap) only, so the internal layout below is free.
//
// ---------------------------------------------------------------------------------------
// Layout (for move authors)
// ---------------------------------------------------------------------------------------
// Every value of U (inputs included) lives in a *slot* (Slot = int32).  Inputs occupy slots
// 0..n-1 forever (slot i holds 1 << i).  A slot is stable while its value stays in U; after a
// removal the slot may be reused by another value, so never keep a Slot across a mutation
// that could have removed it (keep the Mask instead and look it up with slot_of()).
//
// Per slot (all O(1)):
//   mask(s)        the value
//   level(s)       earliest level, or -1 when stuck (unrealizable within the cap)
//   par(s)         witness: slot of the smaller operand (-1 for inputs and stuck values)
//   par_other(s)   slot of the other operand (mask(s) ^ mask(par(s)))
//   kids(s)        slots whose witness uses s (unordered; Python ``kids[v]`` as a set)
//   for_each_recipe(s, f)   f(x, y) once per triple {s, x, y} (mask(x) ^ mask(y) == mask(s));
//                           x, y unordered.  Python ``tri[v]`` == {x, y over all recipes}.
//   degree(s)      number of recipes (|tri[v]| / 2)
//   is_input(s), is_target(s), realized(s) (level >= 0)
// Membership: slot_of(mask) -> slot or -1 (O(1) hash probe); contains(mask).
// Iteration:  for_each_slot(f) visits every value of U (inputs too) in unspecified order;
//             sorted_values() is the vector of non-input slots in ascending mask order
//             (cached; O(|U| log |U|) after a change, O(1) otherwise) == Python values().
// Targets:    targets() (distinct nonzero rows, output order), rows(), is_target_mask(m).
//
// Iteration-order guarantees: none for kids, recipes, for_each_slot.  Anything a move draws
// random numbers over must be sorted first (sorted_values(), or sort masks yourself), exactly
// as the Python moves do.
//
// ---------------------------------------------------------------------------------------
// Mutations, undo and journals
// ---------------------------------------------------------------------------------------
// Every mutation records an entry on one undo stack (the log).  journal() opens a (nested)
// journal at the current top; rollback(j) undoes entries down to it, commit(j) keeps them.
// Closing the outermost journal discards its entries.  With no journal open:
//   * add() / trim() / peel() keep nothing (as Python, nothing can undo them);
//   * remove() / retain() keep their entry so restore() can undo it; a C++ caller that keeps
//     the removal must call release(undo) (or restore it) before the next mutation.
// restore(u) must undo the most recent entry (the top of the log), as in Python.
//
// Complexity (|U| values, d = degree, A = affected witness descendants):
//   add          O(pairs of w) with the pair index, else O(|U|) probes; plus O(lowered values)
//   remove       O(sum of degrees over removed values and A) + re-levelling of A
//   restore      O(size of its record)
//   trim         O(|U|) scan + one remove
//   repair_candidates  O(p2_adj of the stuck values + candidates) with the index, else
//                      O(|stuck| * |U| * |U|) worst case (as Python's scan)
//   unlocks / strands  O(sum of degrees of what they reach)
//   extract      O(sum of degrees of chosen values)
#pragma once

#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "budget.hpp"
#include "mask.hpp"
#include "pyrandom.hpp"
#include "tables.hpp"

namespace xf {

using Slot = int32_t;
constexpr int32_t kNoLevel = -1;
constexpr int32_t kInf = 1 << 30;  // Python INF: "no cap"

// Handle of a recorded removal (remove / retain).  Valid until its entry is undone, released
// or discarded by closing the outermost journal.
struct UndoRef {
    uint32_t index = 0;
    uint64_t serial = 0;
};

// Handle of an open journal.
struct JournalRef {
    uint32_t mark = 0;
    uint64_t serial = 0;
};

// A removal record copied out of the log (the Python binding uses it for removals made with no
// journal open, whose Undo objects may be restored much later).
struct OwnedUndo;

class KernelError : public std::logic_error {
public:
    using std::logic_error::logic_error;
};

class ValueSet {
public:
    // Python ValueSet(n, targets, values, cap=None, pairsums=False); cap < 0 means None.
    // Throws std::invalid_argument with Python's ValueError messages.
    ValueSet(int n, const std::vector<Mask>& rows, const std::vector<Mask>& values, int cap,
             bool pairsums);
    ~ValueSet();
    ValueSet(const ValueSet&) = delete;
    ValueSet& operator=(const ValueSet&) = delete;

    // ------------------------------------------------------------------ attributes
    int n() const { return n_; }
    bool has_cap() const { return cap_ >= 0; }
    int cap() const { return cap_; }  // -1 == None
    const std::vector<Mask>& rows() const { return rows_; }
    const std::vector<Mask>& targets() const { return targets_; }
    bool is_target_mask(const Mask& m) const { return tset_.get(m) != MaskTable::kEmpty; }
    bool is_input_mask(const Mask& m) const { return m.popcount() == 1 && m.lowest_bit() < n_; }

    // ------------------------------------------------------------------ per slot
    Slot slot_of(const Mask& m) const {
        int32_t s = map_.get(m);
        return (s >= 0 && (flags_[static_cast<size_t>(s)] & F_ALIVE)) ? s : -1;
    }
    bool contains(const Mask& m) const { return slot_of(m) >= 0; }
    const Mask& mask(Slot s) const { return mask_[static_cast<size_t>(s)]; }
    int32_t level(Slot s) const { return lev_[static_cast<size_t>(s)]; }
    bool realized(Slot s) const { return lev_[static_cast<size_t>(s)] >= 0; }
    // level of a mask: -1 when absent or stuck
    int32_t level_of(const Mask& m) const {
        Slot s = slot_of(m);
        return s < 0 ? -1 : lev_[static_cast<size_t>(s)];
    }
    Slot par(Slot s) const { return par_[static_cast<size_t>(s)]; }
    Slot par_other(Slot s) const { return par2_[static_cast<size_t>(s)]; }
    const std::vector<Slot>& kids(Slot s) const { return kids_[static_cast<size_t>(s)]; }
    bool is_input(Slot s) const { return flags_[static_cast<size_t>(s)] & F_INPUT; }
    bool is_target(Slot s) const { return flags_[static_cast<size_t>(s)] & F_TARGET; }
    bool alive(Slot s) const { return flags_[static_cast<size_t>(s)] & F_ALIVE; }
    size_t degree(Slot s) const { return tri_[static_cast<size_t>(s)].size(); }
    template <class F>
    void for_each_recipe(Slot s, F f) const {
        for (int32_t t : tri_[static_cast<size_t>(s)]) {
            const Triple& T = trip_[static_cast<size_t>(t)];
            Slot x, y;
            if (T.m[0] == s) {
                x = T.m[1];
                y = T.m[2];
            } else if (T.m[1] == s) {
                x = T.m[0];
                y = T.m[2];
            } else {
                x = T.m[0];
                y = T.m[1];
            }
            f(x, y);
        }
    }
    // Slots of every value of U (inputs included), unordered.
    template <class F>
    void for_each_slot(F f) const {
        for (Slot s : alive_list_) f(s);
    }
    const std::vector<Slot>& alive_slots() const { return alive_list_; }
    // Non-input values ascending (Python values()).  Invalidated by any mutation.
    const std::vector<Slot>& sorted_values() const;
    size_t universe() const { return alive_list_.size(); }  // |U| including inputs
    // Order-free 64-bit digest of U (XOR of a mix of each member), O(1): equal sets have equal
    // digests; the bridge uses it to tell whether U changed (a collision has odds 2^-64).
    uint64_t digest() const { return digest_; }
    size_t slot_capacity() const { return nslots_; }  // slots ever used (all slot ids < this)

    // ------------------------------------------------------------------ queries
    bool ok() const { return ntgt_good_ == targets_.size(); }
    int depth() const;  // -1 == None
    int64_t count() const { return static_cast<int64_t>(nlev_) - n_; }
    void live(std::vector<Slot>& out) const;  // unordered
    int64_t size() const;
    // gates as (signal, signal) pairs and outputs (input index, -1 for a zero row); false when
    // a target is unrealized (Python raises ValueError).
    bool gates(std::vector<std::pair<int32_t, int32_t>>& gates, std::vector<int32_t>& outputs) const;

    // ------------------------------------------------------------------ mutations
    // Python add(w, partners=None): false if w is 0, in U, or a weight-2 value the level-1
    // restriction forbids.
    bool add(const Mask& w) { return add_checked(w, nullptr, 0, false); }
    // add(w, partners): partners is Python's superset hint (filtered exactly as Python does).
    bool add(const Mask& w, const Mask* partners, size_t k) { return add_checked(w, partners, k, true); }
    // add without the level-1 check (bridge, internal trials)
    bool add_unrestricted(const Mask& w);
    // Python remove(values): inputs and absent values are ignored, repeats dropped (first
    // occurrence order kept for undo.removed).
    UndoRef remove(const Mask* values, size_t k);
    UndoRef remove_slots(const Slot* slots, size_t k);
    void restore(UndoRef u);
    // Drop a removal record without undoing it (only the top of the log).
    void release(UndoRef u);
    // Python retain(keep): removes every non-input, non-target value not in keep (ascending).
    UndoRef retain(const TempMaskSet& keep);
    void trim();

    // Undo record contents (valid while the record exists)
    size_t undo_removed_count(UndoRef u) const;
    const Mask& undo_removed(UndoRef u, size_t i) const;
    size_t undo_stuck_count(UndoRef u) const;
    Slot undo_stuck(UndoRef u, size_t i) const;  // slot in U (still a member)
    bool undo_valid(UndoRef u) const;
    bool undo_stuck_has_target(UndoRef u) const;

    // ------------------------------------------------------------------ journals
    JournalRef journal();
    void commit(JournalRef j);
    void rollback(JournalRef j);
    bool journal_open(JournalRef j) const;
    size_t journal_depth() const { return open_.size(); }
    bool journaling() const { return !open_.empty(); }
    // the i-th open journal, outermost first (i < journal_depth())
    JournalRef journal_at(size_t i) const { return JournalRef{open_[i].mark, open_[i].serial}; }
    // Net (added, removed) since the journal's mark, each ascending.
    void journal_changes(JournalRef j, std::vector<Mask>& added, std::vector<Mask>& removed) const;
    // Apply net changes (remove ``removed``, then add ``added`` in order, unrestricted); used by
    // the bridge inside an open journal.
    void apply_changes(const std::vector<Mask>& added, const std::vector<Mask>& removed);

    // ------------------------------------------------------------------ repair
    // Python repair_candidates(stuck, forbid): ascending into out.  ``stuck`` slots that are
    // realized are ignored; repeats are fine.
    void repair_candidates(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                           std::vector<Mask>& out);
    // Cap-free unlock test; stuck = unlevelled members of U (slots).
    bool unlocks(const Mask& w, const std::vector<Slot>& stuck);
    // Partner lists filled by valid_repairs (Python's ``partners`` dict).
    struct PartnerMap {
        std::vector<Mask> keys;
        std::vector<uint32_t> begin;  // keys.size() + 1 offsets into data
        std::vector<Mask> data;
        void clear() {
            keys.clear();
            begin.assign(1, 0);
            data.clear();
        }
        // partners of w, or nullptr
        const Mask* get(const Mask& w, size_t& k) const {
            for (size_t i = 0; i < keys.size(); ++i)
                if (keys[i] == w) {
                    k = begin[i + 1] - begin[i];
                    return data.data() + begin[i];
                }
            return nullptr;
        }
    };
    // Python valid_repairs(stuck, forbid, partners): ascending into out.
    void valid_repairs(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                       std::vector<Mask>& out, PartnerMap* partners = nullptr);

    // strands(v, among): among_mode 0 = None, 1 = the targets (tset), 2 = the slots in ``among``
    bool strands(Slot v, int among_mode = 0, const std::vector<Slot>* among = nullptr);

    // extract(cost, rng, noise): ``cost(slot)`` is Python's cost.get(v, 1).  False (out empty)
    // when a target is stuck (Python None).
    template <class CostFn>
    bool extract(CostFn cost, PyRandom& rng, double noise, std::vector<Slot>& out);

    // peel(rng, budget): returns the number of values removed.
    int64_t peel(PyRandom& rng, Budget* budget);

    // ------------------------------------------------------------------ pair index
    void enable_pairsums();
    void disable_pairsums();
    bool pairsums() const { return p2_on_; }
    void p2_sync();
    size_t p2_pending() const { return p2_added_.size() + p2_removed_.size(); }
    size_t p2_memory_bytes() const;

    // ------------------------------------------------------------------ level-1 restriction
    // allowed == nullptr lifts it.  Returns the offending weight-2 values of U (ascending, at
    // most 8) and leaves the restriction unchanged when there are any.
    std::vector<Mask> restrict_level1(const std::vector<Mask>* allowed);
    bool level1_restricted() const { return l1_on_; }
    bool level1_allowed(const Mask& w) const { return !l1_on_ || l1_.get(w) != MaskTable::kEmpty || w.popcount() != 2; }

    // ------------------------------------------------------------------ debug
    // Recompute every invariant from scratch; empty string when they all hold, else a message.
    std::string check();

    // ------------------------------------------------------------------ binding support
    void detach_top(OwnedUndo& out);   // copy the top (removal) record out and pop it
    UndoRef attach(const OwnedUndo& u);  // push a copied record back (then restore it)
    uint64_t top_serial() const { return log_.empty() ? 0 : log_.back().serial; }
    bool top_is_remove() const { return !log_.empty() && log_.back().kind == E_REMOVE; }

private:
    friend struct OwnedUndo;
    // F_ZOMBIE: removed but still in the pair-index base (keeps its slot and map entry until
    //           p2_sync).  F_PARKED: removed, not in the base, but its slot is still named by a
    //           removal record in the log (hold_ > 0): kept with its map entry so the value can
    //           only ever come back into that slot (restore / rollback need the exact slot).
    enum : uint8_t { F_ALIVE = 1, F_INPUT = 2, F_TARGET = 4, F_ZOMBIE = 8, F_P2ADDED = 16, F_PARKED = 32 };
    enum : uint8_t { E_ADD = 0, E_REMOVE = 1 };

    struct Triple {
        Slot m[3];
        int32_t pos[3];
    };
    struct OldRec {
        Slot s;
        int32_t lev;
        Slot pa, pb;
    };
    struct Entry {
        uint8_t kind;
        Slot slot;      // ADD: slot of w
        Mask wmask;     // ADD: w
        uint64_t serial;
        uint32_t old0, old1;  // OldRec range
        uint32_t rem0, rem1;  // removed (REMOVE)
        uint32_t tri0, tri1;  // saved triples (REMOVE)
        uint32_t stk0, stk1;  // stuck (REMOVE)
    };
    struct OpenJ {
        uint32_t mark;
        uint64_t serial;
    };

    // ---- configuration
    int n_;
    int cap_;
    int lim_;  // cap or kInf
    std::vector<Mask> rows_, targets_;
    MaskTable tset_{0.5};

    // ---- slots
    std::vector<Mask> mask_;
    std::vector<int32_t> lev_;
    std::vector<Slot> par_, par2_;
    std::vector<std::array<int32_t, 2>> kpos_;
    std::vector<std::vector<Slot>> kids_;
    std::vector<std::vector<int32_t>> tri_;
    std::vector<uint8_t> flags_;
    std::vector<int32_t> freepos_;  // position in free_, -1 when not free
    std::vector<int32_t> hold_;     // removal records in the log naming this slot
    size_t nparked_ = 0;
    std::vector<int32_t> apos_;     // position in alive_list_, -1 when not alive
    std::vector<int32_t> ppos_;     // position in p2_added_ / p2_removed_, -1 otherwise
    std::vector<Slot> free_;
    std::vector<Slot> alive_list_;
    size_t nslots_ = 0;  // high-water mark of slot ids
    MaskTable map_{0.5};
    size_t nlev_ = 0;
    size_t ntgt_good_ = 0;
    uint64_t digest_ = 0;
    static uint64_t member_hash(const Mask& m) {
        uint64_t x = m.hash() + 0x632BE59BD9B4E019ull;
        x ^= x >> 31;
        x *= 0xD6E8FEB86659FD93ull;
        return x ^ (x >> 32);
    }
    mutable std::vector<Slot> sorted_;
    mutable bool sorted_dirty_ = true;

    // ---- triples
    std::vector<Triple> trip_;
    std::vector<int32_t> trip_free_;

    // ---- log
    std::vector<Entry> log_;
    std::vector<OldRec> a_old_;
    std::vector<Slot> a_rem_;
    std::vector<Mask> a_remmask_;
    std::vector<std::array<Slot, 3>> a_tri_;
    std::vector<Slot> a_stuck_;
    std::vector<OpenJ> open_;
    uint64_t serial_ = 0;

    // ---- pair index (lazy, over the base B = U - added + removed)
    bool p2_on_ = false;
    MaskTable p2_{0.5};                          // sum -> (count, ref): ref = a member slot
                                                 // (count 1) or an mpairs_ index (count >= 2)
    std::vector<std::vector<Slot>> mpairs_;      // pair minima of the multi sums
    std::vector<int32_t> mpairs_free_;
    std::vector<std::vector<Slot>> adj_;         // per slot: y with x ^ y multi
    std::vector<Slot> p2_added_, p2_removed_;    // removed members are zombies (slot kept)
    std::vector<Slot> p2_base_, p2_zs_, p2_as_;  // p2_sync scratch

    // ---- level-1 restriction
    bool l1_on_ = false;
    MaskTable l1_{0.5};

    // ---- scratch
    Marks mk_d_, mk_aff_, mk_pend_, mk_tent_, mk_chg_, mk_ustuck_, mk_ugot_, mk_saff_, mk_sbad_,
        mk_sgot_, mk_samong_, mk_misc_, mk_rc_, mk_tri_;
    std::vector<int32_t> tent_;
    std::vector<Slot> tpa_, tpb_;
    std::vector<std::vector<Slot>> buckets_;
    std::vector<Slot> stack_, stack2_, vbuf_, vbuf2_, vbuf3_;
    std::vector<Slot> dbuf_, tbuf_, rc_stuck_, vr_stuck_;
    std::vector<Mask> vr_cands_;
    TempMaskSet cand_, tmpset_, tmpset2_;
    std::vector<Mask> mbuf_;
    std::vector<std::pair<Slot, Slot>> pbuf_;

    // ---- internals
    Slot new_slot(const Mask& m);
    void grow_slots(size_t n);
    void free_slot(Slot s);
    void park_or_free(Slot s);  // a dead non-zombie slot: parked while held, else freed
    void unhold(Slot s);
    void revive_parked(Slot s);
    void claim_slot(Slot s, const Mask& m);
    void make_alive(Slot s);
    void make_dead(Slot s);
    void set_lev(Slot s, int32_t l) {
        int32_t o = lev_[static_cast<size_t>(s)];
        if ((o < 0) != (l < 0)) {
            if (l >= 0) {
                ++nlev_;
                if (flags_[static_cast<size_t>(s)] & F_TARGET) ++ntgt_good_;
            } else {
                --nlev_;
                if (flags_[static_cast<size_t>(s)] & F_TARGET) --ntgt_good_;
            }
        }
        lev_[static_cast<size_t>(s)] = l;
    }
    void link(Slot v, Slot a, Slot b);
    void unlink(Slot v);
    int32_t add_triple(Slot a, Slot b, Slot c);
    void del_triple(int32_t t);
    bool less(Slot a, Slot b) const { return mask_[static_cast<size_t>(a)] < mask_[static_cast<size_t>(b)]; }

    bool add_checked(const Mask& w, const Mask* partners, size_t k, bool given);
    // _add: push an ADD entry; returns false when nothing was inserted.
    bool add_entry(const Mask& w, const Mask* partners, size_t k, bool given);
    void unadd_top();       // _unadd of the top ADD entry
    void restore_top();     // _restore of the top REMOVE entry
    void pop_top_record();  // drop the top entry's data
    UndoRef remove_impl(const std::vector<Slot>& D);
    void finish_loose();    // with no journal open, drop the top entry
    void resolve(const std::vector<Slot>& pend, std::vector<Slot>* stuck_out);
    void lower(Slot seed, uint32_t old0);
    void record_old(Slot y);
    void partners_scan(const Mask& w, std::vector<std::pair<Slot, Slot>>& out);
    void partners_index(const Mask& w, std::vector<std::pair<Slot, Slot>>& out);
    void build_index_triples(const std::vector<Slot>& all);
    void close(size_t pos);
    size_t find_open(uint64_t serial) const;
    void truncate_log(uint32_t mark);
    void repairs_by_index(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                          std::vector<Mask>& out);
    void repairs_by_scan(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                         std::vector<Mask>& out);
    void filter_stuck(const std::vector<Slot>& stuck, std::vector<Slot>& out);
    bool in_forbid(const Mask& w, const Mask* forbid, size_t nforbid) const;
    // pair index internals
    void p2_clear();
    void p2_add_value(Slot a, const Slot* xs, size_t n);
    void p2_remove_value(Slot r, const Slot* xs, size_t n);
    void p2_track_added(Slot s);
    void p2_track_removed(Slot s);  // returns via flags whether the slot became a zombie
    void p2_list_remove(std::vector<Slot>& v, Slot s);
    void free_zombies();
    Slot slot_any(const Mask& m) const { return map_.get(m); }  // alive or zombie
    static void vec_discard(std::vector<Slot>& v, Slot s) {
        for (size_t i = 0; i < v.size(); ++i)
            if (v[i] == s) {
                v[i] = v.back();
                v.pop_back();
                return;
            }
    }
    int32_t new_mpairs();
    void free_mpairs(int32_t i);
    bool strands_impl(Slot v, int among_mode, const std::vector<Slot>* among);
};

struct OwnedUndo {
    uint64_t serial = 0;
    std::vector<ValueSet::OldRec> old;
    std::vector<Slot> rem;
    std::vector<Mask> remmask;
    std::vector<std::array<Slot, 3>> tri;
    std::vector<Slot> stuck;
};

// ------------------------------------------------------------------------------ extract
template <class CostFn>
bool ValueSet::extract(CostFn cost, PyRandom& rng, double noise, std::vector<Slot>& out) {
    out.clear();
    Marks& chosen = mk_misc_;
    chosen.begin();
    int32_t maxd = 0;
    std::vector<Slot>& tl = vbuf_;
    tl.clear();
    for (const Mask& t : targets_) {
        Slot s = slot_of(t);
        if (s < 0 || lev_[static_cast<size_t>(s)] < 0) return false;
        if (!(flags_[static_cast<size_t>(s)] & F_INPUT)) {
            if (chosen.add(s)) {
                tl.push_back(s);
                if (lev_[static_cast<size_t>(s)] > maxd) maxd = lev_[static_cast<size_t>(s)];
            }
        }
    }
    if (buckets_.size() < static_cast<size_t>(maxd) + 1) buckets_.resize(static_cast<size_t>(maxd) + 1);
    for (int32_t d = 0; d <= maxd; ++d) buckets_[static_cast<size_t>(d)].clear();
    std::sort(tl.begin(), tl.end(), [this](Slot a, Slot b) { return less(a, b); });
    for (Slot t : tl) buckets_[static_cast<size_t>(lev_[static_cast<size_t>(t)])].push_back(t);
    for (Slot t : tl) out.push_back(t);
    std::vector<Slot>& opts = vbuf2_;
    for (int32_t d = maxd; d > 0; --d) {
        std::vector<Slot>& bucket = buckets_[static_cast<size_t>(d)];
        for (size_t bi = 0; bi < bucket.size(); ++bi) {
            Slot S = bucket[bi];
            opts.clear();
            for_each_recipe(S, [&](Slot x, Slot y) {
                Slot a = less(x, y) ? x : y;
                Slot b = a == x ? y : x;
                int32_t la = lev_[static_cast<size_t>(a)];
                if (la < 0 || la >= d) return;
                int32_t lb = lev_[static_cast<size_t>(b)];
                if (lb < 0 || lb >= d) return;
                opts.push_back(a);
            });
            if (opts.empty()) {
                for (int32_t e = 0; e <= maxd; ++e) buckets_[static_cast<size_t>(e)].clear();
                out.clear();
                return false;  // cannot happen while levels are consistent
            }
            Slot ba;
            if (opts.size() == 1) {
                ba = opts[0];
            } else {
                std::sort(opts.begin(), opts.end(), [this](Slot a, Slot b) { return less(a, b); });
                double best = static_cast<double>(kInf);
                ba = -1;
                const Mask& Sm = mask_[static_cast<size_t>(S)];
                for (Slot a : opts) {
                    Slot b = slot_of(Sm ^ mask_[static_cast<size_t>(a)]);
                    double c = 0.0;
                    if (!chosen.has(a) && !(flags_[static_cast<size_t>(a)] & F_INPUT)) c = cost(a);
                    if (!chosen.has(b) && !(flags_[static_cast<size_t>(b)] & F_INPUT)) c += cost(b);
                    double r = rng.random();
                    double k = c + r * 0.5 + (r < noise ? 1.0 : 0.0);
                    if (k < best) {
                        best = k;
                        ba = a;
                    }
                }
                if (ba < 0) throw KernelError("extract: every recipe cost exceeds 2**30");
            }
            Slot bb = slot_of(mask_[static_cast<size_t>(S)] ^ mask_[static_cast<size_t>(ba)]);
            Slot ps[2] = {ba, bb};
            for (Slot p : ps) {
                if (!(flags_[static_cast<size_t>(p)] & F_INPUT) && chosen.add(p)) {
                    buckets_[static_cast<size_t>(lev_[static_cast<size_t>(p)])].push_back(p);
                    out.push_back(p);
                }
            }
        }
    }
    for (int32_t e = 0; e <= maxd; ++e) buckets_[static_cast<size_t>(e)].clear();
    return true;
}

}  // namespace xf
