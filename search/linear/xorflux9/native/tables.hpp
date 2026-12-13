// tables.hpp -- open-addressing hash tables keyed by Mask (linear probing, power-of-two
// capacity, backward-shift deletion: no tombstones, so lookups stay short after many edits).
//
//   MaskTable   Mask -> (int32 a, int32 b); a == kEmpty marks a free cell.  Used as the
//               value -> slot map (a = slot) and as the pair-sum index (a = count, b = ref).
//   TempMaskSet insert / contains / items with O(1) clear (generation stamps); for per-query
//               scratch sets (repair candidates, journal diffs).
//   Marks       epoch-stamped visited flags over slot indices.
#pragma once

#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <new>
#include <type_traits>
#include <vector>

#if defined(__linux__)
#include <sys/mman.h>
#endif

#include "mask.hpp"

namespace xf {

// Fixed-size array of a trivially copyable T.  Arrays of kHugeMin bytes and more (in practice
// only the pair-sum index: 8 MB at |U| 850) are 2 MiB-aligned and advised for transparent huge
// pages before they are first touched: their probes are random, and with 4 KiB pages most of
// them also missed the TLB.  Contents and behaviour are those of a std::vector.
template <class T>
class TableArray {
    static_assert(std::is_trivially_copyable<T>::value, "TableArray holds plain cells");

public:
    static constexpr size_t kHuge = size_t(2) << 20;
    static constexpr size_t kHugeMin = size_t(4) << 20;
    TableArray() = default;
    ~TableArray() { std::free(p_); }
    TableArray(const TableArray&) = delete;
    TableArray& operator=(const TableArray&) = delete;
    TableArray(TableArray&& o) noexcept { swap(o); }
    TableArray& operator=(TableArray&& o) noexcept {
        swap(o);
        return *this;
    }
    void swap(TableArray& o) noexcept {
        std::swap(p_, o.p_);
        std::swap(n_, o.n_);
    }
    void assign(size_t n, const T& v) {
        std::free(p_);
        p_ = nullptr;
        n_ = 0;
        size_t bytes = n * sizeof(T);
        if (bytes >= kHugeMin) {
            bytes = (bytes + kHuge - 1) / kHuge * kHuge;
            p_ = static_cast<T*>(std::aligned_alloc(kHuge, bytes));
#if defined(__linux__) && defined(MADV_HUGEPAGE)
            if (p_ != nullptr) (void)madvise(p_, bytes, MADV_HUGEPAGE);
#endif
        } else {
            p_ = static_cast<T*>(std::malloc(bytes ? bytes : sizeof(T)));
        }
        if (p_ == nullptr) throw std::bad_alloc();
        n_ = n;
        for (size_t i = 0; i < n; ++i) p_[i] = v;
    }
    size_t size() const { return n_; }
    T* data() { return p_; }
    const T* data() const { return p_; }
    T& operator[](size_t i) { return p_[i]; }
    const T& operator[](size_t i) const { return p_[i]; }
    T* begin() { return p_; }
    T* end() { return p_ + n_; }
    const T* begin() const { return p_; }
    const T* end() const { return p_ + n_; }

private:
    T* p_ = nullptr;
    size_t n_ = 0;
};

class MaskTable {
public:
    static constexpr int32_t kEmpty = std::numeric_limits<int32_t>::min();
    struct Cell {
        Mask k;
        int32_t a;
        int32_t b;
    };

    explicit MaskTable(double max_load = 0.5) : max_load_(max_load) { reset(16); }

    size_t size() const { return n_; }
    size_t capacity() const { return t_.size(); }

    // Membership filter (opt-in, for small tables that are mostly probed for absent keys,
    // such as the value -> slot map): one saturating count per filter bucket, 4 buckets per
    // cell.  A zero count proves a key absent with one byte load and no probe loop; the
    // table's contents and answers are unchanged.  ``fixed_buckets`` (a power of two, tests
    // only) pins the filter size, so saturated buckets can be exercised.
    void enable_filter(size_t fixed_buckets = 0) {
        filtered_ = true;
        fixed_buckets_ = fixed_buckets;
        rebuild_filter();
    }
    bool filtered() const { return filtered_; }

    void clear() {
        if (n_ == 0) return;
        for (auto& c : t_) c.a = kEmpty;
        n_ = 0;
        if (filtered_) std::fill(filt_.begin(), filt_.end(), uint8_t(0));
    }
    // Drop everything and shrink to hold ``expect`` keys without growing.
    void reset(size_t expect) {
        size_t cap = 16;
        while (static_cast<double>(cap) * max_load_ < static_cast<double>(expect) + 1) cap <<= 1;
        t_.assign(cap, Cell{Mask::zero(), kEmpty, 0});
        mask_ = cap - 1;
        shift_ = 64 - __builtin_ctzll(cap);
        n_ = 0;
        limit_ = static_cast<size_t>(static_cast<double>(cap) * max_load_);
        if (filtered_) rebuild_filter();
    }
    void reserve(size_t expect) {
        if (static_cast<double>(expect) + 1 > static_cast<double>(t_.size()) * max_load_) rehash(expect);
    }

    // Hint that k will be looked up soon (no effect on contents; may be stale after a rehash).
    void prefetch(const Mask& k) const { __builtin_prefetch(&t_[home(k)]); }
    // Cell of k, or nullptr.
    Cell* find(const Mask& k) {
        const uint64_t h = k.hash();
        if (filtered_ && filt_[fbucket(h)] == 0) return nullptr;
        size_t i = static_cast<size_t>(h >> shift_);
        for (;;) {
            Cell& c = t_[i];
            if (c.a == kEmpty) return nullptr;
            if (c.k == k) return &c;
            i = (i + 1) & mask_;
        }
    }
    const Cell* find(const Mask& k) const { return const_cast<MaskTable*>(this)->find(k); }
    // ``a`` of k, or kEmpty.
    int32_t get(const Mask& k) const {
        const uint64_t h = k.hash();
        if (filtered_ && filt_[fbucket(h)] == 0) return kEmpty;
        size_t i = static_cast<size_t>(h >> shift_);
        for (;;) {
            const Cell& c = t_[i];
            if (c.a == kEmpty || c.k == k) return c.a;
            i = (i + 1) & mask_;
        }
    }
    // Insert a new key (must be absent); returns its cell (valid until the next insert/erase).
    Cell* insert(const Mask& k, int32_t a, int32_t b = 0) {
        if (n_ + 1 > limit_) rehash(n_ + 1);
        const uint64_t h = k.hash();
        size_t i = static_cast<size_t>(h >> shift_);
        while (t_[i].a != kEmpty) i = (i + 1) & mask_;
        t_[i].k = k;
        t_[i].a = a;
        t_[i].b = b;
        ++n_;
        if (filtered_) finc(h);
        return &t_[i];
    }
    // Cell of k, inserted with (a, b) when absent; ``fresh`` tells which.
    Cell* find_or_insert(const Mask& k, int32_t a, int32_t b, bool& fresh) {
        if (n_ + 1 > limit_) rehash(n_ + 1);
        const uint64_t h = k.hash();
        size_t i = static_cast<size_t>(h >> shift_);
        for (;;) {
            Cell& c = t_[i];
            if (c.a == kEmpty) {
                c.k = k;
                c.a = a;
                c.b = b;
                ++n_;
                if (filtered_) finc(h);
                fresh = true;
                return &c;
            }
            if (c.k == k) {
                fresh = false;
                return &c;
            }
            i = (i + 1) & mask_;
        }
    }
    // Remove the cell holding k (must be present).
    void erase(Cell* cell) {
        size_t i = static_cast<size_t>(cell - t_.data());
        if (filtered_) fdec(cell->k.hash());
        size_t j = i;
        for (;;) {
            j = (j + 1) & mask_;
            if (t_[j].a == kEmpty) break;
            size_t h = home(t_[j].k);
            // t_[j] may move to the hole at i iff its home is not cyclically in (i, j].
            bool stay = (i <= j) ? (i < h && h <= j) : (i < h || h <= j);
            if (!stay) {
                t_[i] = t_[j];
                i = j;
            }
        }
        t_[i].a = kEmpty;
        --n_;
    }
    bool erase(const Mask& k) {
        Cell* c = find(k);
        if (c == nullptr) return false;
        erase(c);
        return true;
    }
    template <class F>
    void for_each(F f) const {
        for (const auto& c : t_)
            if (c.a != kEmpty) f(c);
    }
    size_t memory_bytes() const { return t_.size() * sizeof(Cell) + filt_.size(); }

private:
    TableArray<Cell> t_;
    size_t mask_ = 0;
    int shift_ = 60;
    size_t n_ = 0;
    size_t limit_ = 0;
    double max_load_;
    bool filtered_ = false;
    size_t fixed_buckets_ = 0;
    std::vector<uint8_t> filt_;
    size_t fmask_ = 0;

    size_t home(const Mask& k) const { return static_cast<size_t>(k.hash() >> shift_); }
    // filter bucket: hash bits below the ones home() uses (for tables up to 2^40 cells)
    size_t fbucket(uint64_t h) const { return static_cast<size_t>(h >> 4) & fmask_; }
    void finc(uint64_t h) {
        uint8_t& c = filt_[fbucket(h)];
        if (c != 255) ++c;  // a saturated count stays (the bucket then always probes)
    }
    void fdec(uint64_t h) {
        uint8_t& c = filt_[fbucket(h)];
        if (c != 255) --c;
    }
    void rebuild_filter() {
        filt_.assign(fixed_buckets_ ? fixed_buckets_ : t_.size() * 4, uint8_t(0));
        fmask_ = filt_.size() - 1;
        for (const auto& c : t_)
            if (c.a != kEmpty) finc(c.k.hash());
    }

    void rehash(size_t need) {
        TableArray<Cell> old;
        old.swap(t_);
        size_t cap = old.size() ? old.size() : 16;
        while (static_cast<double>(cap) * max_load_ < static_cast<double>(need) + 1) cap <<= 1;
        t_.assign(cap, Cell{Mask::zero(), kEmpty, 0});
        mask_ = cap - 1;
        shift_ = 64 - __builtin_ctzll(cap);
        limit_ = static_cast<size_t>(static_cast<double>(cap) * max_load_);
        n_ = 0;
        for (const auto& c : old) {
            if (c.a == kEmpty) continue;
            size_t i = home(c.k);
            while (t_[i].a != kEmpty) i = (i + 1) & mask_;
            t_[i] = c;
            ++n_;
        }
        if (filtered_) rebuild_filter();
    }
};

// Scratch set of masks with O(1) clear; remembers insertion order in ``items``.
class TempMaskSet {
public:
    TempMaskSet() { grow(64); }
    void clear() {
        items_.clear();
        if (++gen_ == 0) {
            std::fill(stamp_.begin(), stamp_.end(), 0u);
            gen_ = 1;
        }
    }
    // true when k was not yet in the set
    bool insert(const Mask& k) {
        if ((items_.size() + 1) * 2 > keys_.size()) grow(keys_.size() * 2);
        size_t i = home(k);
        for (;;) {
            if (stamp_[i] != gen_) {
                stamp_[i] = gen_;
                keys_[i] = k;
                items_.push_back(k);
                return true;
            }
            if (keys_[i] == k) return false;
            i = (i + 1) & mask_;
        }
    }
    bool contains(const Mask& k) const {
        size_t i = home(k);
        for (;;) {
            if (stamp_[i] != gen_) return false;
            if (keys_[i] == k) return true;
            i = (i + 1) & mask_;
        }
    }
    const std::vector<Mask>& items() const { return items_; }
    size_t size() const { return items_.size(); }
    bool empty() const { return items_.empty(); }

private:
    std::vector<Mask> keys_;
    std::vector<uint32_t> stamp_;
    std::vector<Mask> items_;
    uint32_t gen_ = 1;
    size_t mask_ = 0;
    int shift_ = 58;

    size_t home(const Mask& k) const { return static_cast<size_t>(k.hash() >> shift_); }
    void grow(size_t cap) {
        if (cap < 64) cap = 64;
        keys_.assign(cap, Mask::zero());
        stamp_.assign(cap, 0u);
        gen_ = 1;
        mask_ = cap - 1;
        shift_ = 64 - __builtin_ctzll(cap);
        std::vector<Mask> old;
        old.swap(items_);
        for (const auto& k : old) insert(k);
    }
};

// Epoch-stamped flags over slot indices (clear in O(1)).
class Marks {
public:
    void resize(size_t n) {
        if (s_.size() < n) s_.resize(n, 0u);
    }
    void begin() {
        if (++epoch_ == 0) {
            std::fill(s_.begin(), s_.end(), 0u);
            epoch_ = 1;
        }
    }
    bool has(int32_t i) const { return s_[static_cast<size_t>(i)] == epoch_; }
    void set(int32_t i) { s_[static_cast<size_t>(i)] = epoch_; }
    void unset(int32_t i) { s_[static_cast<size_t>(i)] = 0u; }
    // set and report whether it was newly set
    bool add(int32_t i) {
        uint32_t& x = s_[static_cast<size_t>(i)];
        if (x == epoch_) return false;
        x = epoch_;
        return true;
    }

private:
    std::vector<uint32_t> s_;
    uint32_t epoch_ = 1;
};

}  // namespace xf
