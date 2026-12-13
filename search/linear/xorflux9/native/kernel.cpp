// kernel.cpp -- implementation of the native ValueSet (see kernel.hpp).
//
// Each function names the Python method it ports; the comments there explain the algorithm.
// Python sets become slot lists plus epoch-stamped Marks; dicts keyed by masks become slot
// arrays.  Where Python iterates a set, the result here never depends on the order (the
// differential tests in tests/test_native_kernel.py check every observable).
#include "kernel.hpp"

#include <algorithm>
#include <climits>
#include <cstdio>
#include <sstream>

namespace xf {

namespace {

// Decimal text of a mask (messages only).
std::string mask_str(const Mask& m) {
    uint64_t w[kWords];
    for (int i = 0; i < kWords; ++i) w[i] = m.w[i];
    std::string out;
    for (;;) {
        bool zero = true;
        for (int i = 0; i < kWords; ++i)
            if (w[i]) zero = false;
        if (zero) break;
        unsigned __int128 rem = 0;
        for (int i = kWords - 1; i >= 0; --i) {
            unsigned __int128 cur = (rem << 64) | w[i];
            w[i] = static_cast<uint64_t>(cur / 10);
            rem = cur % 10;
        }
        out.push_back(static_cast<char>('0' + static_cast<int>(rem)));
    }
    if (out.empty()) out = "0";
    std::reverse(out.begin(), out.end());
    return out;
}

}  // namespace

// ============================================================================== construction
ValueSet::ValueSet(int n, const std::vector<Mask>& rows, const std::vector<Mask>& values, int cap,
                   bool pairsums)
    : n_(n), cap_(cap), lim_(cap >= 0 ? cap : kInf) {
    if (n <= 0) throw std::invalid_argument("n must be a positive int");
    if (n > kMaxBits) throw std::invalid_argument("n exceeds the width of this native module");
    Mask outside = ~Mask::low_bits(n);
    for (const Mask& t : rows)
        if (!(t & outside).is_zero())
            throw std::invalid_argument("target row " + mask_str(t) + " outside " + std::to_string(n) + " inputs");
    rows_ = rows;
    for (const Mask& t : rows) {
        if (t.is_zero()) continue;
        bool fresh;
        tset_.find_or_insert(t, static_cast<int32_t>(targets_.size()), 0, fresh);
        if (fresh) targets_.push_back(t);
    }
    std::vector<Mask> extra;
    extra.reserve(values.size() + targets_.size());
    for (const Mask& v : values) {
        if (v.is_zero() || is_input_mask(v)) continue;
        if (!(v & outside).is_zero())
            throw std::invalid_argument("value " + mask_str(v) + " outside " + std::to_string(n) + " inputs");
        extra.push_back(v);
    }
    for (const Mask& t : targets_)
        if (!is_input_mask(t)) extra.push_back(t);
    std::sort(extra.begin(), extra.end());
    extra.erase(std::unique(extra.begin(), extra.end()), extra.end());
    grow_slots(static_cast<size_t>(n) + extra.size() + 16);
    map_.enable_filter();  // most probes of the value map are for absent values
    map_.reserve(static_cast<size_t>(n) + extra.size());
    std::vector<Slot> all;
    all.reserve(static_cast<size_t>(n) + extra.size());
    for (int i = 0; i < n; ++i) {
        Slot s = new_slot(Mask::unit(i));
        flags_[static_cast<size_t>(s)] |= F_INPUT;
        set_lev(s, 0);
        all.push_back(s);
    }
    std::vector<Slot> rest;
    rest.reserve(extra.size());
    for (const Mask& v : extra) {
        Slot s = new_slot(v);
        all.push_back(s);
        rest.push_back(s);
    }
    std::sort(all.begin(), all.end(), [this](Slot a, Slot b) { return less(a, b); });
    build_index_triples(all);
    if (pairsums) enable_pairsums();
    resolve(rest, nullptr);
}

ValueSet::~ValueSet() = default;

void ValueSet::grow_slots(size_t n) {
    if (mask_.size() >= n) return;
    mask_.resize(n, Mask::zero());
    lev_.resize(n, kNoLevel);
    par_.resize(n, -1);
    par2_.resize(n, -1);
    kpos_.resize(n, {-1, -1});
    kids_.resize(n);
    tri_.resize(n);
    flags_.resize(n, 0);
    freepos_.resize(n, -1);
    hold_.resize(n, 0);
    apos_.resize(n, -1);
    ppos_.resize(n, -1);
    adj_.resize(n);
    tent_.resize(n, 0);
    tpa_.resize(n, -1);
    tpb_.resize(n, -1);
    for (Marks* m : {&mk_d_, &mk_aff_, &mk_pend_, &mk_tent_, &mk_chg_, &mk_ustuck_, &mk_ugot_, &mk_saff_,
                     &mk_sbad_, &mk_sgot_, &mk_samong_, &mk_misc_, &mk_rc_, &mk_tri_})
        m->resize(n);
}

// A value enters U: revive its zombie slot (removed since the pair-index base), else take a
// free slot or grow.
Slot ValueSet::new_slot(const Mask& m) {
    int32_t z = map_.get(m);
    Slot s;
    if (z >= 0) {
        s = z;
        uint8_t f = flags_[static_cast<size_t>(s)];
        if (f & F_ZOMBIE) {
            flags_[static_cast<size_t>(s)] = static_cast<uint8_t>(f & ~F_ZOMBIE);
            p2_list_remove(p2_removed_, s);
        } else if (f & F_PARKED) {
            revive_parked(s);
        } else {
            throw KernelError("new_slot: value already present");
        }
    } else {
        if (!free_.empty()) {
            s = free_.back();
            free_.pop_back();
            freepos_[static_cast<size_t>(s)] = -1;
        } else {
            s = static_cast<Slot>(nslots_);
            ++nslots_;
            if (nslots_ > mask_.size()) grow_slots(std::max<size_t>(64, 2 * mask_.size()));
        }
        mask_[static_cast<size_t>(s)] = m;
        map_.insert(m, s);
        flags_[static_cast<size_t>(s)] = is_target_mask(m) ? F_TARGET : 0;
        if (p2_on_) {
            flags_[static_cast<size_t>(s)] |= F_P2ADDED;
            ppos_[static_cast<size_t>(s)] = static_cast<int32_t>(p2_added_.size());
            p2_added_.push_back(s);
        }
    }
    lev_[static_cast<size_t>(s)] = kNoLevel;
    par_[static_cast<size_t>(s)] = par2_[static_cast<size_t>(s)] = -1;
    make_alive(s);
    return s;
}

// Restore a removed value into exactly its old slot.
void ValueSet::claim_slot(Slot s, const Mask& m) {
    uint8_t f = flags_[static_cast<size_t>(s)];
    if ((f & F_ZOMBIE) && mask_[static_cast<size_t>(s)] == m) {
        flags_[static_cast<size_t>(s)] = static_cast<uint8_t>(f & ~F_ZOMBIE);
        p2_list_remove(p2_removed_, s);
    } else if ((f & F_PARKED) && mask_[static_cast<size_t>(s)] == m) {
        revive_parked(s);
    } else {
        int32_t p = freepos_[static_cast<size_t>(s)];
        if (p < 0) throw KernelError("restore: the slot of a removed value was reused (state changed since the remove)");
        Slot last = free_.back();
        free_[static_cast<size_t>(p)] = last;
        freepos_[static_cast<size_t>(last)] = p;
        free_.pop_back();
        freepos_[static_cast<size_t>(s)] = -1;
        mask_[static_cast<size_t>(s)] = m;
        if (map_.get(m) != MaskTable::kEmpty) throw KernelError("restore: value already present");
        map_.insert(m, s);
        flags_[static_cast<size_t>(s)] = is_target_mask(m) ? F_TARGET : 0;
        if (is_input_mask(m)) flags_[static_cast<size_t>(s)] |= F_INPUT;
        if (p2_on_) {
            flags_[static_cast<size_t>(s)] |= F_P2ADDED;
            ppos_[static_cast<size_t>(s)] = static_cast<int32_t>(p2_added_.size());
            p2_added_.push_back(s);
        }
    }
    lev_[static_cast<size_t>(s)] = kNoLevel;
    par_[static_cast<size_t>(s)] = par2_[static_cast<size_t>(s)] = -1;
    make_alive(s);
}

void ValueSet::make_alive(Slot s) {
    digest_ ^= member_hash(mask_[static_cast<size_t>(s)]);
    flags_[static_cast<size_t>(s)] |= F_ALIVE;
    apos_[static_cast<size_t>(s)] = static_cast<int32_t>(alive_list_.size());
    alive_list_.push_back(s);
    sorted_dirty_ = true;
}

// A value leaves U (its level and links are already cleared): zombie while the pair index
// still counts it in its base, else free the slot.
void ValueSet::make_dead(Slot s) {
    digest_ ^= member_hash(mask_[static_cast<size_t>(s)]);
    int32_t p = apos_[static_cast<size_t>(s)];
    Slot last = alive_list_.back();
    alive_list_[static_cast<size_t>(p)] = last;
    apos_[static_cast<size_t>(last)] = p;
    alive_list_.pop_back();
    apos_[static_cast<size_t>(s)] = -1;
    flags_[static_cast<size_t>(s)] &= static_cast<uint8_t>(~F_ALIVE);
    sorted_dirty_ = true;
    if (p2_on_) {
        if (flags_[static_cast<size_t>(s)] & F_P2ADDED) {
            flags_[static_cast<size_t>(s)] &= static_cast<uint8_t>(~F_P2ADDED);
            p2_list_remove(p2_added_, s);
            park_or_free(s);
        } else {
            flags_[static_cast<size_t>(s)] |= F_ZOMBIE;
            ppos_[static_cast<size_t>(s)] = static_cast<int32_t>(p2_removed_.size());
            p2_removed_.push_back(s);
        }
    } else {
        park_or_free(s);
    }
}

void ValueSet::park_or_free(Slot s) {
    if (hold_[static_cast<size_t>(s)] > 0) {
        flags_[static_cast<size_t>(s)] = F_PARKED;
        ++nparked_;
    } else {
        free_slot(s);
    }
}

void ValueSet::unhold(Slot s) {
    if (--hold_[static_cast<size_t>(s)] == 0 && (flags_[static_cast<size_t>(s)] & F_PARKED)) {
        --nparked_;
        flags_[static_cast<size_t>(s)] = 0;
        free_slot(s);
    }
}

// A parked value re-enters U (into its own slot); it is not in the pair-index base.
void ValueSet::revive_parked(Slot s) {
    --nparked_;
    const Mask& m = mask_[static_cast<size_t>(s)];
    flags_[static_cast<size_t>(s)] = is_target_mask(m) ? F_TARGET : 0;
    if (p2_on_) {
        flags_[static_cast<size_t>(s)] |= F_P2ADDED;
        ppos_[static_cast<size_t>(s)] = static_cast<int32_t>(p2_added_.size());
        p2_added_.push_back(s);
    }
}

void ValueSet::free_slot(Slot s) {
    map_.erase(mask_[static_cast<size_t>(s)]);
    flags_[static_cast<size_t>(s)] = 0;
    adj_[static_cast<size_t>(s)].clear();
    freepos_[static_cast<size_t>(s)] = static_cast<int32_t>(free_.size());
    free_.push_back(s);
}

void ValueSet::p2_list_remove(std::vector<Slot>& v, Slot s) {
    int32_t p = ppos_[static_cast<size_t>(s)];
    Slot last = v.back();
    v[static_cast<size_t>(p)] = last;
    ppos_[static_cast<size_t>(last)] = p;
    v.pop_back();
    ppos_[static_cast<size_t>(s)] = -1;
}

// ============================================================================== links
void ValueSet::link(Slot v, Slot a, Slot b) {
    par_[static_cast<size_t>(v)] = a;
    par2_[static_cast<size_t>(v)] = b;
    auto& ka = kids_[static_cast<size_t>(a)];
    kpos_[static_cast<size_t>(v)][0] = static_cast<int32_t>(ka.size());
    ka.push_back(v);
    auto& kb = kids_[static_cast<size_t>(b)];
    kpos_[static_cast<size_t>(v)][1] = static_cast<int32_t>(kb.size());
    kb.push_back(v);
}

void ValueSet::unlink(Slot v) {
    for (int j = 0; j < 2; ++j) {
        Slot p = j == 0 ? par_[static_cast<size_t>(v)] : par2_[static_cast<size_t>(v)];
        int32_t pos = kpos_[static_cast<size_t>(v)][j];
        auto& list = kids_[static_cast<size_t>(p)];
        Slot last = list.back();
        list[static_cast<size_t>(pos)] = last;
        list.pop_back();
        if (last != v) kpos_[static_cast<size_t>(last)][par_[static_cast<size_t>(last)] == p ? 0 : 1] = pos;
    }
    par_[static_cast<size_t>(v)] = par2_[static_cast<size_t>(v)] = -1;
}

int32_t ValueSet::add_triple(Slot a, Slot b, Slot c) {
    int32_t t;
    if (!trip_free_.empty()) {
        t = trip_free_.back();
        trip_free_.pop_back();
    } else {
        t = static_cast<int32_t>(trip_.size());
        trip_.push_back(Triple{});
    }
    Triple& T = trip_[static_cast<size_t>(t)];
    T.m[0] = a;
    T.m[1] = b;
    T.m[2] = c;
    for (int j = 0; j < 3; ++j) {
        auto& list = tri_[static_cast<size_t>(T.m[j])];
        T.pos[j] = static_cast<int32_t>(list.size());
        list.push_back(t);
    }
    return t;
}

void ValueSet::del_triple(int32_t t) {
    Triple& T = trip_[static_cast<size_t>(t)];
    for (int j = 0; j < 3; ++j) {
        Slot s = T.m[j];
        auto& list = tri_[static_cast<size_t>(s)];
        int32_t p = T.pos[j];
        int32_t last = list.back();
        list[static_cast<size_t>(p)] = last;
        list.pop_back();
        if (last != t) {
            Triple& L = trip_[static_cast<size_t>(last)];
            int jj = L.m[0] == s ? 0 : (L.m[1] == s ? 1 : 2);
            L.pos[jj] = p;
        }
    }
    trip_free_.push_back(t);
}

// Python _build_index: every triple {a, b, a ^ b} of U once (a < b < a ^ b).
void ValueSet::build_index_triples(const std::vector<Slot>& all) {
    for (size_t i = 0; i < all.size(); ++i) {
        const Mask a = mask_[static_cast<size_t>(all[i])];
        for (size_t j = i + 1; j < all.size(); ++j) {
            const Mask& b = mask_[static_cast<size_t>(all[j])];
            Slot c = slot_of(a ^ b);
            if (c >= 0 && b < mask_[static_cast<size_t>(c)]) add_triple(all[i], all[j], c);
        }
    }
}

const std::vector<Slot>& ValueSet::sorted_values() const {
    if (sorted_dirty_) {
        sorted_.clear();
        for (Slot s : alive_list_)
            if (!(flags_[static_cast<size_t>(s)] & F_INPUT)) sorted_.push_back(s);
        std::sort(sorted_.begin(), sorted_.end(), [this](Slot a, Slot b) { return less(a, b); });
        sorted_dirty_ = false;
    }
    return sorted_;
}

// ============================================================================== levelling
// Python _resolve: exact levels and canonical witnesses for the unlevelled values ``pend``.
void ValueSet::resolve(const std::vector<Slot>& pend, std::vector<Slot>* stuck_out) {
    mk_pend_.begin();
    for (Slot s : pend) mk_pend_.set(s);
    mk_tent_.begin();
    int32_t dmin = INT32_MAX, dmax = -1;
    auto push = [&](int32_t d, Slot v) {
        if (buckets_.size() <= static_cast<size_t>(d)) buckets_.resize(static_cast<size_t>(d) + 1);
        buckets_[static_cast<size_t>(d)].push_back(v);
        if (d < dmin) dmin = d;
        if (d > dmax) dmax = d;
    };
    for (Slot v : pend) {
        int32_t best = kInf;
        Slot bp = -1, bq = -1;
        for_each_recipe(v, [&](Slot x, Slot y) {
            int32_t lx = lev_[static_cast<size_t>(x)];
            if (lx < 0) return;
            int32_t ly = lev_[static_cast<size_t>(y)];
            if (ly < 0) return;
            Slot a = less(x, y) ? x : y;
            Slot b = a == x ? y : x;
            int32_t m = lx > ly ? lx : ly;
            if (m < best || (m == best && less(a, bp))) {
                best = m;
                bp = a;
                bq = b;
            }
        });
        if (bp >= 0 && best < lim_) {
            ++best;
            tent_[static_cast<size_t>(v)] = best;
            tpa_[static_cast<size_t>(v)] = bp;
            tpb_[static_cast<size_t>(v)] = bq;
            mk_tent_.set(v);
            push(best, v);
        }
    }
    if (dmax >= 0) {
        for (int32_t d = dmin; d <= dmax; ++d) {
            for (size_t i = 0; i < buckets_[static_cast<size_t>(d)].size(); ++i) {
                Slot v = buckets_[static_cast<size_t>(d)][i];
                if (lev_[static_cast<size_t>(v)] >= 0 || tent_[static_cast<size_t>(v)] != d) continue;
                set_lev(v, d);
                link(v, tpa_[static_cast<size_t>(v)], tpb_[static_cast<size_t>(v)]);
                if (d >= lim_) continue;
                for (int32_t t : tri_[static_cast<size_t>(v)]) {
                    const Triple& T = trip_[static_cast<size_t>(t)];
                    Slot o1, o2;
                    if (T.m[0] == v) {
                        o1 = T.m[1];
                        o2 = T.m[2];
                    } else if (T.m[1] == v) {
                        o1 = T.m[0];
                        o2 = T.m[2];
                    } else {
                        o1 = T.m[0];
                        o2 = T.m[1];
                    }
                    for (int dir = 0; dir < 2; ++dir) {
                        Slot x = dir == 0 ? o1 : o2;  // operand
                        Slot y = dir == 0 ? o2 : o1;  // value built by (v, x)
                        if (!mk_pend_.has(y) || lev_[static_cast<size_t>(y)] >= 0) continue;
                        int32_t lx = lev_[static_cast<size_t>(x)];
                        if (lx < 0) continue;
                        int32_t m = 1 + (d > lx ? d : lx);
                        if (m > lim_) continue;
                        Slot k = less(x, v) ? x : v;
                        Slot kb = k == x ? v : x;
                        if (!mk_tent_.has(y) || m < tent_[static_cast<size_t>(y)]) {
                            mk_tent_.set(y);
                            tent_[static_cast<size_t>(y)] = m;
                            tpa_[static_cast<size_t>(y)] = k;
                            tpb_[static_cast<size_t>(y)] = kb;
                            push(m, y);
                        } else if (m == tent_[static_cast<size_t>(y)] && less(k, tpa_[static_cast<size_t>(y)])) {
                            tpa_[static_cast<size_t>(y)] = k;
                            tpb_[static_cast<size_t>(y)] = kb;
                        }
                    }
                }
            }
            buckets_[static_cast<size_t>(d)].clear();
        }
    }
    if (stuck_out != nullptr)
        for (Slot v : pend)
            if (lev_[static_cast<size_t>(v)] < 0) stuck_out->push_back(v);
}

void ValueSet::record_old(Slot y) {
    if (mk_chg_.add(y))
        a_old_.push_back(OldRec{y, lev_[static_cast<size_t>(y)], par_[static_cast<size_t>(y)],
                                par2_[static_cast<size_t>(y)]});
}

// Python _lower: propagate level decreases and better tied witnesses from ``seed``.
void ValueSet::lower(Slot seed, uint32_t /*old0*/) {
    int32_t d0 = lev_[static_cast<size_t>(seed)];
    int32_t dmax = d0;
    if (buckets_.size() <= static_cast<size_t>(d0)) buckets_.resize(static_cast<size_t>(d0) + 1);
    buckets_[static_cast<size_t>(d0)].push_back(seed);
    for (int32_t d = d0; d <= dmax; ++d) {
        if (d < lim_) {
            for (size_t i = 0; i < buckets_[static_cast<size_t>(d)].size(); ++i) {
                Slot u = buckets_[static_cast<size_t>(d)][i];
                if (lev_[static_cast<size_t>(u)] != d) continue;
                int32_t m = d + 1;
                for (size_t ti = 0; ti < tri_[static_cast<size_t>(u)].size(); ++ti) {
                    const Triple& T = trip_[static_cast<size_t>(tri_[static_cast<size_t>(u)][ti])];
                    Slot o1, o2;
                    if (T.m[0] == u) {
                        o1 = T.m[1];
                        o2 = T.m[2];
                    } else if (T.m[1] == u) {
                        o1 = T.m[0];
                        o2 = T.m[2];
                    } else {
                        o1 = T.m[0];
                        o2 = T.m[1];
                    }
                    for (int dir = 0; dir < 2; ++dir) {
                        Slot x = dir == 0 ? o1 : o2;
                        Slot y = dir == 0 ? o2 : o1;
                        int32_t lx = lev_[static_cast<size_t>(x)];
                        if (lx < 0) continue;
                        int32_t mm = lx < d ? m : lx + 1;
                        int32_t ly = lev_[static_cast<size_t>(y)];
                        if (ly >= 0 && ly < mm) continue;
                        if (mm > lim_) continue;
                        Slot k = less(x, u) ? x : u;
                        Slot kb = k == x ? u : x;
                        if (ly < 0 || mm < ly) {
                            record_old(y);
                            if (ly >= 0) unlink(y);
                            set_lev(y, mm);
                            link(y, k, kb);
                            if (buckets_.size() <= static_cast<size_t>(mm)) buckets_.resize(static_cast<size_t>(mm) + 1);
                            buckets_[static_cast<size_t>(mm)].push_back(y);
                            if (mm > dmax) dmax = mm;
                        } else if (mm == ly && less(k, par_[static_cast<size_t>(y)])) {
                            record_old(y);
                            unlink(y);
                            link(y, k, kb);
                        }
                    }
                }
            }
        }
        buckets_[static_cast<size_t>(d)].clear();
    }
}

// ============================================================================== add
void ValueSet::partners_scan(const Mask& w, std::vector<std::pair<Slot, Slot>>& out) {
    for (Slot x : alive_list_) {
        const Mask& mx = mask_[static_cast<size_t>(x)];
        Slot y = slot_of(mx ^ w);
        if (y >= 0 && mx < mask_[static_cast<size_t>(y)]) out.emplace_back(x, y);
    }
}

// Python _p2_partners: base pairs of w from the index, minus removed members, plus pairs
// through values added since the base.
void ValueSet::partners_index(const Mask& w, std::vector<std::pair<Slot, Slot>>& out) {
    mk_tri_.begin();
    const MaskTable::Cell* c = p2_.find(w);
    if (c != nullptr) {
        if (c->a == 1) {
            Slot x = c->b;
            Slot y = slot_any(mask_[static_cast<size_t>(x)] ^ w);
            if (!(flags_[static_cast<size_t>(x)] & F_ZOMBIE) && !(flags_[static_cast<size_t>(y)] & F_ZOMBIE)) {
                mk_tri_.set(x);
                mk_tri_.set(y);
                out.emplace_back(x, y);
            }
        } else {
            for (Slot x : mpairs_[static_cast<size_t>(c->b)]) {
                Slot y = slot_any(mask_[static_cast<size_t>(x)] ^ w);
                if (!(flags_[static_cast<size_t>(x)] & F_ZOMBIE) && !(flags_[static_cast<size_t>(y)] & F_ZOMBIE)) {
                    mk_tri_.set(x);
                    mk_tri_.set(y);
                    out.emplace_back(x, y);
                }
            }
        }
    }
    for (Slot a : p2_added_) {
        if (mk_tri_.has(a)) continue;
        Slot y = slot_of(mask_[static_cast<size_t>(a)] ^ w);
        if (y >= 0) {
            mk_tri_.set(a);
            mk_tri_.set(y);
            out.emplace_back(a, y);
        }
    }
}

bool ValueSet::add_checked(const Mask& w, const Mask* partners, size_t k, bool given) {
    if (l1_on_ && w.popcount() == 2 && l1_.get(w) == MaskTable::kEmpty) return false;
    if (!add_entry(w, partners, k, given)) return false;
    finish_loose();
    return true;
}

bool ValueSet::add_unrestricted(const Mask& w) {
    if (!add_entry(w, nullptr, 0, false)) return false;
    finish_loose();
    return true;
}

// Python _add: insert w (journaling an ADD entry with its change record).
bool ValueSet::add_entry(const Mask& w, const Mask* partners, size_t k, bool given) {
    if (w.is_zero()) return false;
    if (slot_of(w) >= 0) return false;
    pbuf_.clear();
    if (given) {
        mk_tri_.begin();
        for (size_t i = 0; i < k; ++i) {
            Slot x = slot_of(partners[i]);
            if (x < 0 || mk_tri_.has(x)) continue;
            Slot y = slot_of(partners[i] ^ w);
            if (y < 0) continue;
            mk_tri_.set(x);
            mk_tri_.set(y);
            pbuf_.emplace_back(x, y);
        }
    } else if (p2_on_) {
        partners_index(w, pbuf_);
    } else {
        partners_scan(w, pbuf_);
    }
    Slot s = new_slot(w);
    Entry e{};
    e.kind = E_ADD;
    e.slot = s;
    e.wmask = w;
    e.serial = ++serial_;
    e.old0 = e.old1 = static_cast<uint32_t>(a_old_.size());
    e.rem0 = e.rem1 = static_cast<uint32_t>(a_rem_.size());
    e.tri0 = e.tri1 = static_cast<uint32_t>(a_tri_.size());
    e.stk0 = e.stk1 = static_cast<uint32_t>(a_stuck_.size());
    log_.push_back(e);
    int32_t best = kInf;
    Slot bp = -1, bq = -1;
    for (const auto& pr : pbuf_) {
        add_triple(s, pr.first, pr.second);
        int32_t lx = lev_[static_cast<size_t>(pr.first)];
        if (lx < 0) continue;
        int32_t ly = lev_[static_cast<size_t>(pr.second)];
        if (ly < 0) continue;
        Slot a = less(pr.first, pr.second) ? pr.first : pr.second;
        Slot b = a == pr.first ? pr.second : pr.first;
        int32_t m = lx > ly ? lx : ly;
        if (m < best || (m == best && less(a, bp))) {
            best = m;
            bp = a;
            bq = b;
        }
    }
    if (bp >= 0 && best < lim_) {
        set_lev(s, best + 1);
        link(s, bp, bq);
        mk_chg_.begin();
        lower(s, e.old0);
    }
    log_.back().old1 = static_cast<uint32_t>(a_old_.size());
    return true;
}

// Python _unadd: exact inverse of the top ADD entry.
void ValueSet::unadd_top() {
    const Entry e = log_.back();
    for (uint32_t i = e.old0; i < e.old1; ++i) {
        const OldRec& r = a_old_[i];
        if (par_[static_cast<size_t>(r.s)] >= 0) unlink(r.s);
        set_lev(r.s, r.lev);
        if (r.lev >= 0 && r.pa >= 0) link(r.s, r.pa, r.pb);
    }
    Slot w = e.slot;
    if (par_[static_cast<size_t>(w)] >= 0) unlink(w);
    set_lev(w, kNoLevel);
    auto& tl = tri_[static_cast<size_t>(w)];
    while (!tl.empty()) del_triple(tl.back());
    make_dead(w);
    a_old_.resize(e.old0);
    log_.pop_back();
}

// ============================================================================== remove
UndoRef ValueSet::remove(const Mask* values, size_t k) {
    dbuf_.clear();
    mk_d_.begin();
    for (size_t i = 0; i < k; ++i) {
        Slot s = slot_of(values[i]);
        if (s < 0 || (flags_[static_cast<size_t>(s)] & F_INPUT)) continue;
        if (mk_d_.add(s)) dbuf_.push_back(s);
    }
    return remove_impl(dbuf_);
}

UndoRef ValueSet::remove_slots(const Slot* slots, size_t k) {
    if (k && slots == dbuf_.data()) throw KernelError("remove_slots: argument aliases an internal buffer");
    dbuf_.clear();
    mk_d_.begin();
    for (size_t i = 0; i < k; ++i) {
        Slot s = slots[i];
        if (s < 0 || static_cast<size_t>(s) >= nslots_ || !(flags_[static_cast<size_t>(s)] & F_ALIVE) ||
            (flags_[static_cast<size_t>(s)] & F_INPUT))
            continue;
        if (mk_d_.add(s)) dbuf_.push_back(s);
    }
    return remove_impl(dbuf_);
}

// Python _remove.  D: distinct non-input members, marked in mk_d_.
UndoRef ValueSet::remove_impl(const std::vector<Slot>& D) {
    // witness descendants of D outside D
    std::vector<Slot>& aff = vbuf3_;
    aff.clear();
    mk_aff_.begin();
    stack_.clear();
    for (Slot v : D) stack_.push_back(v);
    while (!stack_.empty()) {
        Slot x = stack_.back();
        stack_.pop_back();
        for (Slot c : kids_[static_cast<size_t>(x)]) {
            if (!mk_d_.has(c) && mk_aff_.add(c)) {
                aff.push_back(c);
                stack_.push_back(c);
            }
        }
    }
    Entry e{};
    e.kind = E_REMOVE;
    e.slot = -1;
    e.serial = ++serial_;
    e.old0 = static_cast<uint32_t>(a_old_.size());
    for (Slot v : D)
        a_old_.push_back(OldRec{v, lev_[static_cast<size_t>(v)], par_[static_cast<size_t>(v)], par2_[static_cast<size_t>(v)]});
    for (Slot v : aff)
        a_old_.push_back(OldRec{v, lev_[static_cast<size_t>(v)], par_[static_cast<size_t>(v)], par2_[static_cast<size_t>(v)]});
    e.old1 = static_cast<uint32_t>(a_old_.size());
    for (Slot v : aff) {
        unlink(v);
        set_lev(v, kNoLevel);
    }
    for (Slot v : D) {
        if (par_[static_cast<size_t>(v)] >= 0) unlink(v);
        set_lev(v, kNoLevel);
    }
    e.rem0 = static_cast<uint32_t>(a_rem_.size());
    for (Slot v : D) {
        a_rem_.push_back(v);
        a_remmask_.push_back(mask_[static_cast<size_t>(v)]);
    }
    e.rem1 = static_cast<uint32_t>(a_rem_.size());
    e.tri0 = static_cast<uint32_t>(a_tri_.size());
    for (Slot v : D) {
        auto& tl = tri_[static_cast<size_t>(v)];
        while (!tl.empty()) {
            int32_t t = tl.back();
            const Triple& T = trip_[static_cast<size_t>(t)];
            a_tri_.push_back({T.m[0], T.m[1], T.m[2]});
            del_triple(t);
        }
    }
    e.tri1 = static_cast<uint32_t>(a_tri_.size());
    for (Slot v : D) {
        ++hold_[static_cast<size_t>(v)];
        make_dead(v);
    }
    e.stk0 = static_cast<uint32_t>(a_stuck_.size());
    if (!aff.empty()) {
        // resolve() reads aff (vbuf3_) and writes the stuck slots to a_stuck_
        resolve(aff, &a_stuck_);
    }
    e.stk1 = static_cast<uint32_t>(a_stuck_.size());
    log_.push_back(e);
    return UndoRef{static_cast<uint32_t>(log_.size() - 1), e.serial};
}

// Python _restore: exact inverse of the top REMOVE entry.
void ValueSet::restore_top() {
    const Entry e = log_.back();
    // values re-enter in reverse removal order (each into its own slot)
    for (uint32_t i = e.rem1; i-- > e.rem0;) claim_slot(a_rem_[i], a_remmask_[i]);
    for (uint32_t i = e.tri0; i < e.tri1; ++i) add_triple(a_tri_[i][0], a_tri_[i][1], a_tri_[i][2]);
    for (uint32_t i = e.old0; i < e.old1; ++i) {
        Slot s = a_old_[i].s;
        if (par_[static_cast<size_t>(s)] >= 0) unlink(s);
        set_lev(s, kNoLevel);
    }
    for (uint32_t i = e.old0; i < e.old1; ++i) {
        const OldRec& r = a_old_[i];
        if (r.lev >= 0) {
            set_lev(r.s, r.lev);
            if (r.pa >= 0) link(r.s, r.pa, r.pb);
        }
    }
    pop_top_record();
}

void ValueSet::pop_top_record() {
    const Entry& e = log_.back();
    if (e.kind == E_REMOVE)
        for (uint32_t i = e.rem0; i < e.rem1; ++i) unhold(a_rem_[i]);
    a_old_.resize(e.old0);
    a_rem_.resize(e.rem0);
    a_remmask_.resize(e.rem0);
    a_tri_.resize(e.tri0);
    a_stuck_.resize(e.stk0);
    log_.pop_back();
}

void ValueSet::finish_loose() {
    if (open_.empty() && !log_.empty()) pop_top_record();
}

void ValueSet::restore(UndoRef u) {
    if (log_.empty() || log_.back().serial != u.serial || log_.back().kind != E_REMOVE)
        throw std::invalid_argument("restore() must undo the most recent journaled remove()");
    restore_top();
}

void ValueSet::release(UndoRef u) {
    if (log_.empty() || log_.back().serial != u.serial)
        throw std::invalid_argument("release() must drop the most recent record");
    pop_top_record();
}

bool ValueSet::undo_valid(UndoRef u) const {
    return u.index < log_.size() && log_[u.index].serial == u.serial && log_[u.index].kind == E_REMOVE;
}
size_t ValueSet::undo_removed_count(UndoRef u) const {
    const Entry& e = log_[u.index];
    return e.rem1 - e.rem0;
}
const Mask& ValueSet::undo_removed(UndoRef u, size_t i) const { return a_remmask_[log_[u.index].rem0 + i]; }
size_t ValueSet::undo_stuck_count(UndoRef u) const {
    const Entry& e = log_[u.index];
    return e.stk1 - e.stk0;
}
Slot ValueSet::undo_stuck(UndoRef u, size_t i) const { return a_stuck_[log_[u.index].stk0 + i]; }
bool ValueSet::undo_stuck_has_target(UndoRef u) const {
    const Entry& e = log_[u.index];
    for (uint32_t i = e.stk0; i < e.stk1; ++i)
        if (flags_[static_cast<size_t>(a_stuck_[i])] & F_TARGET) return true;
    return false;
}

void ValueSet::detach_top(OwnedUndo& out) {
    const Entry& e = log_.back();
    if (e.kind != E_REMOVE) throw KernelError("detach_top: not a removal");
    out.serial = e.serial;
    out.old.assign(a_old_.begin() + e.old0, a_old_.begin() + e.old1);
    out.rem.assign(a_rem_.begin() + e.rem0, a_rem_.begin() + e.rem1);
    out.remmask.assign(a_remmask_.begin() + e.rem0, a_remmask_.begin() + e.rem1);
    out.tri.assign(a_tri_.begin() + e.tri0, a_tri_.begin() + e.tri1);
    out.stuck.assign(a_stuck_.begin() + e.stk0, a_stuck_.begin() + e.stk1);
    pop_top_record();
}

UndoRef ValueSet::attach(const OwnedUndo& u0) {
    // The record names the slots its values had.  Each must still be available for exactly
    // that value: free, or its own zombie / parked slot.  A removal made with no journal open
    // may be restored after unrelated edits that were undone or that reused its slots (the
    // log held nothing then, so nothing else names these slots): such values are moved to
    // another slot and the copied record is rewritten.
    const OwnedUndo* u = &u0;
    OwnedUndo moved;
    std::vector<std::pair<Slot, Slot>> remap;
    for (size_t i = 0; i < u0.rem.size(); ++i) {
        Slot s = u0.rem[i];
        const Mask& m = u0.remmask[i];
        int32_t at = map_.get(m);
        Slot want = s;
        if (at >= 0) {
            if (flags_[static_cast<size_t>(at)] & F_ALIVE) throw std::invalid_argument("restore: value already present");
            want = at;  // its zombie / parked slot
        } else if (static_cast<size_t>(s) >= nslots_ || freepos_[static_cast<size_t>(s)] < 0) {
            want = static_cast<Slot>(nslots_);
            ++nslots_;
            if (nslots_ > mask_.size()) grow_slots(std::max<size_t>(64, 2 * mask_.size()));
            freepos_[static_cast<size_t>(want)] = static_cast<int32_t>(free_.size());
            free_.push_back(want);
        }
        if (want != s) remap.emplace_back(s, want);
    }
    if (!remap.empty()) {
        moved = u0;
        auto tr = [&remap](Slot x) {
            for (const auto& p : remap)
                if (p.first == x) return p.second;
            return x;
        };
        for (auto& r : moved.old) {
            r.s = tr(r.s);
            if (r.pa >= 0) r.pa = tr(r.pa);
            if (r.pb >= 0) r.pb = tr(r.pb);
        }
        for (auto& s : moved.rem) s = tr(s);
        for (auto& t : moved.tri)
            for (auto& s : t) s = tr(s);
        u = &moved;
    }
    Entry e{};
    e.kind = E_REMOVE;
    e.slot = -1;
    e.serial = u->serial;
    e.old0 = static_cast<uint32_t>(a_old_.size());
    a_old_.insert(a_old_.end(), u->old.begin(), u->old.end());
    e.old1 = static_cast<uint32_t>(a_old_.size());
    e.rem0 = static_cast<uint32_t>(a_rem_.size());
    a_rem_.insert(a_rem_.end(), u->rem.begin(), u->rem.end());
    a_remmask_.insert(a_remmask_.end(), u->remmask.begin(), u->remmask.end());
    e.rem1 = static_cast<uint32_t>(a_rem_.size());
    for (Slot s : u->rem) ++hold_[static_cast<size_t>(s)];
    e.tri0 = static_cast<uint32_t>(a_tri_.size());
    a_tri_.insert(a_tri_.end(), u->tri.begin(), u->tri.end());
    e.tri1 = static_cast<uint32_t>(a_tri_.size());
    e.stk0 = static_cast<uint32_t>(a_stuck_.size());
    a_stuck_.insert(a_stuck_.end(), u->stuck.begin(), u->stuck.end());
    e.stk1 = static_cast<uint32_t>(a_stuck_.size());
    log_.push_back(e);
    return UndoRef{static_cast<uint32_t>(log_.size() - 1), e.serial};
}

UndoRef ValueSet::retain(const TempMaskSet& keep) {
    std::vector<Slot> D;
    for (Slot s : sorted_values()) {
        if ((flags_[static_cast<size_t>(s)] & F_TARGET) || keep.contains(mask_[static_cast<size_t>(s)])) continue;
        D.push_back(s);
    }
    return remove_slots(D.data(), D.size());
}

// Python trim: stuck non-targets and, cascading, every non-target no witness uses.
void ValueSet::trim() {
    Marks& dead = mk_misc_;
    dead.begin();
    std::vector<Slot>& list = tbuf_;
    list.clear();
    std::vector<Slot>& stack = stack2_;
    stack.clear();
    for (Slot s : alive_list_) {
        uint8_t f = flags_[static_cast<size_t>(s)];
        if (f & (F_INPUT | F_TARGET)) continue;
        if (lev_[static_cast<size_t>(s)] < 0) {
            dead.set(s);
            list.push_back(s);
        } else if (kids_[static_cast<size_t>(s)].empty()) {
            stack.push_back(s);
        }
    }
    while (!stack.empty()) {
        Slot v = stack.back();
        stack.pop_back();
        if (!dead.add(v)) continue;
        list.push_back(v);
        Slot ps[2] = {par_[static_cast<size_t>(v)], par2_[static_cast<size_t>(v)]};
        for (Slot p : ps) {
            if (flags_[static_cast<size_t>(p)] & (F_INPUT | F_TARGET)) continue;
            if (dead.has(p)) continue;
            bool all = true;
            for (Slot c : kids_[static_cast<size_t>(p)])
                if (!dead.has(c)) {
                    all = false;
                    break;
                }
            if (all) stack.push_back(p);
        }
    }
    if (!list.empty()) {
        remove_slots(list.data(), list.size());
        finish_loose();
    }
}

// ============================================================================== journals
JournalRef ValueSet::journal() {
    if (open_.empty() && p2_on_ && p2_pending()) p2_sync();
    OpenJ j{static_cast<uint32_t>(log_.size()), ++serial_};
    open_.push_back(j);
    return JournalRef{j.mark, j.serial};
}

size_t ValueSet::find_open(uint64_t serial) const {
    for (size_t i = open_.size(); i-- > 0;)
        if (open_[i].serial == serial) return i;
    return SIZE_MAX;
}

bool ValueSet::journal_open(JournalRef j) const { return find_open(j.serial) != SIZE_MAX; }

void ValueSet::truncate_log(uint32_t mark) {
    while (log_.size() > mark) pop_top_record();
}

void ValueSet::close(size_t pos) {
    uint32_t mark = open_[pos].mark;
    open_.resize(pos);
    if (open_.empty()) truncate_log(mark);
}

void ValueSet::rollback(JournalRef j) {
    size_t pos = find_open(j.serial);
    if (pos == SIZE_MAX) throw std::invalid_argument("journal is not open on this state");
    uint32_t mark = open_[pos].mark;
    while (log_.size() > mark) {
        if (log_.back().kind == E_ADD) unadd_top();
        else restore_top();
    }
    close(pos);
}

void ValueSet::commit(JournalRef j) {
    size_t pos = find_open(j.serial);
    if (pos == SIZE_MAX) throw std::invalid_argument("journal is not open on this state");
    close(pos);
}

void ValueSet::journal_changes(JournalRef j, std::vector<Mask>& added, std::vector<Mask>& removed) const {
    size_t pos = find_open(j.serial);
    if (pos == SIZE_MAX) throw std::invalid_argument("journal is closed");
    MaskTable add_t(0.5), rem_t(0.5);
    for (size_t i = open_[pos].mark; i < log_.size(); ++i) {
        const Entry& e = log_[i];
        if (e.kind == E_ADD) {
            if (!rem_t.erase(e.wmask)) {
                bool fresh;
                add_t.find_or_insert(e.wmask, 1, 0, fresh);
            }
        } else {
            for (uint32_t r = e.rem0; r < e.rem1; ++r) {
                const Mask& v = a_remmask_[r];
                if (!add_t.erase(v)) {
                    bool fresh;
                    rem_t.find_or_insert(v, 1, 0, fresh);
                }
            }
        }
    }
    added.clear();
    removed.clear();
    add_t.for_each([&](const MaskTable::Cell& c) { added.push_back(c.k); });
    rem_t.for_each([&](const MaskTable::Cell& c) { removed.push_back(c.k); });
    std::sort(added.begin(), added.end());
    std::sort(removed.begin(), removed.end());
}

void ValueSet::apply_changes(const std::vector<Mask>& added, const std::vector<Mask>& removed) {
    if (!removed.empty()) {
        remove(removed.data(), removed.size());
        finish_loose();
    }
    for (const Mask& w : added) add_unrestricted(w);
}

// ============================================================================== queries
int ValueSet::depth() const {
    int d = 0;
    for (const Mask& t : targets_) {
        int32_t l = level_of(t);
        if (l < 0) return -1;
        if (l > d) d = l;
    }
    return d;
}

void ValueSet::live(std::vector<Slot>& out) const {
    out.clear();
    Marks& seen = const_cast<Marks&>(mk_misc_);
    seen.begin();
    std::vector<Slot>& stack = const_cast<std::vector<Slot>&>(stack2_);
    stack.clear();
    for (const Mask& t : targets_) {
        Slot s = slot_of(t);
        if (s >= 0 && !(flags_[static_cast<size_t>(s)] & F_INPUT) && par_[static_cast<size_t>(s)] >= 0) stack.push_back(s);
    }
    while (!stack.empty()) {
        Slot v = stack.back();
        stack.pop_back();
        if (!seen.add(v)) continue;
        out.push_back(v);
        Slot a = par_[static_cast<size_t>(v)], b = par2_[static_cast<size_t>(v)];
        if (!(flags_[static_cast<size_t>(a)] & F_INPUT) && !seen.has(a)) stack.push_back(a);
        if (!(flags_[static_cast<size_t>(b)] & F_INPUT) && !seen.has(b)) stack.push_back(b);
    }
}

int64_t ValueSet::size() const {
    std::vector<Slot> l;
    live(l);
    return static_cast<int64_t>(l.size());
}

bool ValueSet::gates(std::vector<std::pair<int32_t, int32_t>>& g, std::vector<int32_t>& outputs) const {
    std::vector<Slot> order;
    live(order);
    std::sort(order.begin(), order.end(), [this](Slot a, Slot b) {
        int32_t la = lev_[static_cast<size_t>(a)], lb = lev_[static_cast<size_t>(b)];
        if (la != lb) return la < lb;
        return less(a, b);
    });
    std::vector<int32_t> idx(mask_.size(), -1);
    for (int i = 0; i < n_; ++i) idx[static_cast<size_t>(i)] = i;
    g.clear();
    int32_t i = n_;
    for (Slot v : order) {
        g.emplace_back(idx[static_cast<size_t>(par_[static_cast<size_t>(v)])], idx[static_cast<size_t>(par2_[static_cast<size_t>(v)])]);
        idx[static_cast<size_t>(v)] = i++;
    }
    outputs.clear();
    bool okk = true;
    for (const Mask& t : rows_) {
        if (t.is_zero()) {
            outputs.push_back(-1);
            continue;
        }
        Slot s = slot_of(t);
        int32_t x = s < 0 ? -1 : idx[static_cast<size_t>(s)];
        if (x < 0) okk = false;
        outputs.push_back(x);
    }
    return okk;
}

// ============================================================================== repair
bool ValueSet::in_forbid(const Mask& w, const Mask* forbid, size_t nforbid) const {
    for (size_t i = 0; i < nforbid; ++i)
        if (forbid[i] == w) return true;
    return false;
}

void ValueSet::filter_stuck(const std::vector<Slot>& stuck, std::vector<Slot>& out) {
    out.clear();
    mk_rc_.begin();
    for (Slot s : stuck) {
        if (s < 0 || static_cast<size_t>(s) >= nslots_ || !(flags_[static_cast<size_t>(s)] & F_ALIVE)) continue;
        if (lev_[static_cast<size_t>(s)] >= 0) continue;
        if (mk_rc_.add(s)) out.push_back(s);
    }
}

void ValueSet::repair_candidates(const std::vector<Slot>& stuck_in, const Mask* forbid, size_t nforbid,
                                 std::vector<Mask>& out) {
    out.clear();
    if (p2_on_ && p2_pending() > 64) p2_sync();
    std::vector<Slot>& stuck = rc_stuck_;
    filter_stuck(stuck_in, stuck);
    if (stuck.empty()) return;
    if (p2_on_) repairs_by_index(stuck, forbid, nforbid, out);
    else repairs_by_scan(stuck, forbid, nforbid, out);
    if (l1_on_) {
        size_t j = 0;
        for (size_t i = 0; i < out.size(); ++i)
            if (out[i].popcount() != 2 || l1_.get(out[i]) != MaskTable::kEmpty) out[j++] = out[i];
        out.resize(j);
    }
    std::sort(out.begin(), out.end());
}

// Python _repairs_by_index (unordered output).
void ValueSet::repairs_by_index(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                                std::vector<Mask>& out) {
    std::vector<Slot>& new_avail = vbuf_;
    new_avail.clear();
    for (Slot x : p2_added_)
        if (lev_[static_cast<size_t>(x)] >= 0) new_avail.push_back(x);
    TempMaskSet& cand = cand_;
    cand.clear();
    auto lv = [this](Slot s) { return s >= 0 && lev_[static_cast<size_t>(s)] >= 0; };
    for (Slot s : stuck) {
        if (flags_[static_cast<size_t>(s)] & F_P2ADDED) continue;  // base stuck only
        const Mask& ms = mask_[static_cast<size_t>(s)];
        for (Slot a : adj_[static_cast<size_t>(s)])
            if (lev_[static_cast<size_t>(a)] >= 0) cand.insert(ms ^ mask_[static_cast<size_t>(a)]);
    }
    if (!new_avail.empty()) {
        for (Slot s : stuck) {
            if (flags_[static_cast<size_t>(s)] & F_P2ADDED) continue;
            const Mask& ms = mask_[static_cast<size_t>(s)];
            for (Slot x : new_avail) {
                Mask t = ms ^ mask_[static_cast<size_t>(x)];
                const MaskTable::Cell* c = p2_.find(t);
                if (c != nullptr) {
                    if (c->a == 1) {
                        Slot a = c->b;
                        Slot y = slot_any(mask_[static_cast<size_t>(a)] ^ t);
                        if (lv(a) && lv(y)) {
                            cand.insert(ms ^ mask_[static_cast<size_t>(a)]);
                            cand.insert(ms ^ mask_[static_cast<size_t>(y)]);
                        }
                    } else {
                        for (Slot a : mpairs_[static_cast<size_t>(c->b)]) {
                            Slot y = slot_any(mask_[static_cast<size_t>(a)] ^ t);
                            if (lv(a) && lv(y)) {
                                cand.insert(ms ^ mask_[static_cast<size_t>(a)]);
                                cand.insert(ms ^ mask_[static_cast<size_t>(y)]);
                            }
                        }
                    }
                }
                for (Slot y : new_avail) {
                    Slot a = slot_of(t ^ mask_[static_cast<size_t>(y)]);
                    if (a >= 0 && lev_[static_cast<size_t>(a)] >= 0 && !(flags_[static_cast<size_t>(a)] & F_P2ADDED))
                        cand.insert(ms ^ mask_[static_cast<size_t>(a)]);
                }
            }
            for (Slot x : new_avail) cand.insert(ms ^ mask_[static_cast<size_t>(x)]);
        }
    }
    bool any_new_stuck = false;
    for (Slot s : stuck)
        if (flags_[static_cast<size_t>(s)] & F_P2ADDED) any_new_stuck = true;
    if (any_new_stuck) {
        for (Slot s : stuck) {
            if (!(flags_[static_cast<size_t>(s)] & F_P2ADDED)) continue;
            const Mask& ms = mask_[static_cast<size_t>(s)];
            for (Slot a : alive_list_)
                if (lev_[static_cast<size_t>(a)] >= 0) cand.insert(ms ^ mask_[static_cast<size_t>(a)]);
        }
    }
    const std::vector<Mask>& items = cand.items();
    constexpr size_t kPrefetch = 8;  // overlap the index probes' cache misses
    for (size_t i = 0; i < items.size() && i < kPrefetch; ++i) p2_.prefetch(items[i]);
    for (size_t ci = 0; ci < items.size(); ++ci) {
        if (ci + kPrefetch < items.size()) p2_.prefetch(items[ci + kPrefetch]);
        const Mask& w = items[ci];
        if (slot_of(w) >= 0) continue;
        if (in_forbid(w, forbid, nforbid)) continue;
        const MaskTable::Cell* c = p2_.find(w);
        if (c != nullptr) {
            if (c->a == 1) {
                Slot a = c->b;
                if (lv(a) && lv(slot_any(mask_[static_cast<size_t>(a)] ^ w))) {
                    out.push_back(w);
                    continue;
                }
            } else {
                bool found = false;
                for (Slot a : mpairs_[static_cast<size_t>(c->b)])
                    if (lv(a) && lv(slot_any(mask_[static_cast<size_t>(a)] ^ w))) {
                        found = true;
                        break;
                    }
                if (found) {
                    out.push_back(w);
                    continue;
                }
            }
        }
        for (Slot x : new_avail)
            if (lv(slot_of(mask_[static_cast<size_t>(x)] ^ w))) {
                out.push_back(w);
                break;
            }
    }
}

// Python _repairs_by_scan (unordered output).
void ValueSet::repairs_by_scan(const std::vector<Slot>& stuck, const Mask* forbid, size_t nforbid,
                               std::vector<Mask>& out) {
    std::vector<Slot>& avail = vbuf_;
    avail.clear();
    for (Slot a : alive_list_)
        if (lev_[static_cast<size_t>(a)] >= 0) avail.push_back(a);
    TempMaskSet& X = cand_;
    X.clear();
    for (Slot s : stuck) {
        const Mask& ms = mask_[static_cast<size_t>(s)];
        for (Slot a : avail) {
            Mask w = ms ^ mask_[static_cast<size_t>(a)];
            if (slot_of(w) >= 0) continue;
            if (in_forbid(w, forbid, nforbid)) continue;
            X.insert(w);
        }
    }
    for (const Mask& w : X.items()) {
        for (Slot a : avail) {
            Slot b = slot_of(w ^ mask_[static_cast<size_t>(a)]);
            if (b >= 0 && lev_[static_cast<size_t>(b)] >= 0) {
                out.push_back(w);
                break;
            }
        }
    }
}

// Python unlocks: cap-free test that inserting w makes every stuck target realizable.
bool ValueSet::unlocks(const Mask& w, const std::vector<Slot>& stuck) {
    mk_ustuck_.begin();
    int64_t need = 0;
    for (Slot s : stuck)
        if (mk_ustuck_.add(s) && (flags_[static_cast<size_t>(s)] & F_TARGET)) ++need;
    if (need == 0) return true;
    mk_ugot_.begin();
    std::vector<Slot>& stack = stack_;
    stack.clear();
    for (Slot s : stuck) {
        if (mk_ugot_.has(s)) continue;
        Slot y = slot_of(mask_[static_cast<size_t>(s)] ^ w);
        if (y >= 0 && lev_[static_cast<size_t>(y)] >= 0) {
            mk_ugot_.set(s);
            stack.push_back(s);
            if (flags_[static_cast<size_t>(s)] & F_TARGET) --need;
        }
    }
    while (!stack.empty() && need) {
        Slot u = stack.back();
        stack.pop_back();
        Slot y = slot_of(mask_[static_cast<size_t>(u)] ^ w);
        if (y >= 0 && mk_ustuck_.has(y) && mk_ugot_.add(y)) {
            stack.push_back(y);
            if (flags_[static_cast<size_t>(y)] & F_TARGET) --need;
        }
        for (int32_t t : tri_[static_cast<size_t>(u)]) {
            const Triple& T = trip_[static_cast<size_t>(t)];
            Slot o1, o2;
            if (T.m[0] == u) {
                o1 = T.m[1];
                o2 = T.m[2];
            } else if (T.m[1] == u) {
                o1 = T.m[0];
                o2 = T.m[2];
            } else {
                o1 = T.m[0];
                o2 = T.m[1];
            }
            for (int dir = 0; dir < 2; ++dir) {
                Slot x = dir == 0 ? o1 : o2;
                Slot z = dir == 0 ? o2 : o1;
                if (mk_ustuck_.has(z) && !mk_ugot_.has(z) && (lev_[static_cast<size_t>(x)] >= 0 || mk_ugot_.has(x))) {
                    mk_ugot_.set(z);
                    stack.push_back(z);
                    if (flags_[static_cast<size_t>(z)] & F_TARGET) --need;
                }
            }
        }
    }
    return need == 0;
}

void ValueSet::valid_repairs(const std::vector<Slot>& stuck_in, const Mask* forbid, size_t nforbid,
                             std::vector<Mask>& out, PartnerMap* partners) {
    out.clear();
    Mask absent = Mask::zero();
    int nabsent = 0;
    for (const Mask& t : targets_)
        if (slot_of(t) < 0) {
            if (nabsent == 0) absent = t;
            ++nabsent;
        }
    if (nabsent) {
        if (nabsent > 1 || in_forbid(absent, forbid, nforbid)) return;
        out.push_back(absent);
    } else {
        std::vector<Slot>& stuck = vr_stuck_;
        filter_stuck(stuck_in, stuck);
        std::vector<Mask>& cands = vr_cands_;
        repair_candidates(stuck, forbid, nforbid, cands);
        for (const Mask& w : cands)
            if (unlocks(w, stuck)) out.push_back(w);
    }
    if (!out.empty() && (nabsent || cap_ >= 0)) {
        size_t j = 0;
        for (size_t i = 0; i < out.size(); ++i) {
            Mask w = out[i];
            add_entry(w, nullptr, 0, false);
            if (partners != nullptr) {
                Slot s = log_.back().slot;
                partners->keys.push_back(w);
                for_each_recipe(s, [&](Slot x, Slot y) {
                    partners->data.push_back(mask_[static_cast<size_t>(x)]);
                    partners->data.push_back(mask_[static_cast<size_t>(y)]);
                });
                partners->begin.push_back(static_cast<uint32_t>(partners->data.size()));
            }
            bool good = ok();
            unadd_top();
            if (good) out[j++] = w;
        }
        out.resize(j);
    }
}

bool ValueSet::strands(Slot v, int among_mode, const std::vector<Slot>* among) {
    return strands_impl(v, among_mode, among);
}

// Python strands.
bool ValueSet::strands_impl(Slot v, int among_mode, const std::vector<Slot>* among) {
    std::vector<Slot>& aff = vbuf2_;
    aff.clear();
    mk_saff_.begin();
    std::vector<Slot>& stack = stack_;
    stack.clear();
    stack.push_back(v);
    while (!stack.empty()) {
        Slot x = stack.back();
        stack.pop_back();
        for (Slot c : kids_[static_cast<size_t>(x)])
            if (mk_saff_.add(c)) {
                aff.push_back(c);
                stack.push_back(c);
            }
    }
    if (aff.empty()) return false;
    int64_t need;
    if (among_mode == 2) mk_samong_.begin();
    if (among_mode != 0) {
        if (among_mode == 2)
            for (Slot s : *among)
                if (s >= 0) mk_samong_.set(s);
        need = 0;
        for (Slot y : aff)
            if (among_mode == 1 ? (flags_[static_cast<size_t>(y)] & F_TARGET) != 0 : mk_samong_.has(y)) ++need;
        if (need == 0) return false;
    } else {
        need = -1;
    }
    auto in_among = [&](Slot y) {
        if (among_mode == 0) return false;
        if (among_mode == 1) return (flags_[static_cast<size_t>(y)] & F_TARGET) != 0;
        return mk_samong_.has(y);
    };
    mk_sbad_.begin();
    for (Slot y : aff) mk_sbad_.set(y);
    mk_sbad_.set(v);
    mk_sgot_.begin();
    size_t got = 0;
    stack.clear();
    for (Slot y : aff) {
        for (int32_t t : tri_[static_cast<size_t>(y)]) {
            const Triple& T = trip_[static_cast<size_t>(t)];
            Slot x, z;
            if (T.m[0] == y) {
                x = T.m[1];
                z = T.m[2];
            } else if (T.m[1] == y) {
                x = T.m[0];
                z = T.m[2];
            } else {
                x = T.m[0];
                z = T.m[1];
            }
            if (!mk_sbad_.has(x) && !mk_sbad_.has(z) && lev_[static_cast<size_t>(x)] >= 0 &&
                lev_[static_cast<size_t>(z)] >= 0) {
                mk_sgot_.set(y);
                ++got;
                stack.push_back(y);
                if (in_among(y)) --need;
                break;
            }
        }
    }
    if (need == 0) return false;
    while (!stack.empty()) {
        Slot u = stack.back();
        stack.pop_back();
        for (int32_t t : tri_[static_cast<size_t>(u)]) {
            const Triple& T = trip_[static_cast<size_t>(t)];
            Slot o1, o2;
            if (T.m[0] == u) {
                o1 = T.m[1];
                o2 = T.m[2];
            } else if (T.m[1] == u) {
                o1 = T.m[0];
                o2 = T.m[2];
            } else {
                o1 = T.m[0];
                o2 = T.m[1];
            }
            for (int dir = 0; dir < 2; ++dir) {
                Slot x = dir == 0 ? o1 : o2;
                Slot y = dir == 0 ? o2 : o1;
                if (mk_saff_.has(y) && !mk_sgot_.has(y) &&
                    (mk_sgot_.has(x) || (!mk_sbad_.has(x) && lev_[static_cast<size_t>(x)] >= 0))) {
                    mk_sgot_.set(y);
                    ++got;
                    stack.push_back(y);
                    if (in_among(y)) {
                        --need;
                        if (need == 0) return false;
                    }
                }
            }
        }
    }
    if (need < 0) return got < aff.size();
    return true;
}

// Python peel.
int64_t ValueSet::peel(PyRandom& rng, Budget* budget) {
    int64_t removed = 0;
    bool progress = true;
    std::vector<Mask> order;
    while (progress) {
        progress = false;
        order.clear();
        for (Slot s : sorted_values())
            if (!(flags_[static_cast<size_t>(s)] & F_TARGET)) order.push_back(mask_[static_cast<size_t>(s)]);
        rng.shuffle(order);
        for (const Mask& m : order) {
            Slot s = slot_of(m);
            if (s < 0) continue;
            if (budget != nullptr) {
                if (budget->exhausted()) return removed;
                budget->tick(1);
            }
            if (strands_impl(s, 0, nullptr)) continue;
            UndoRef u = remove_slots(&s, 1);
            if (undo_stuck_count(u) != 0) {
                restore_top();
            } else {
                ++removed;
                progress = true;
                finish_loose();
            }
        }
    }
    return removed;
}

// ============================================================================== pair index
int32_t ValueSet::new_mpairs() {
    if (!mpairs_free_.empty()) {
        int32_t i = mpairs_free_.back();
        mpairs_free_.pop_back();
        return i;
    }
    mpairs_.emplace_back();
    return static_cast<int32_t>(mpairs_.size() - 1);
}

void ValueSet::free_mpairs(int32_t i) {
    mpairs_[static_cast<size_t>(i)].clear();
    mpairs_free_.push_back(i);
}

// pair {a, x} joins the index (x over xs[0..n))
void ValueSet::p2_add_value(Slot a, const Slot* xs, size_t n) {
    const Mask ma = mask_[static_cast<size_t>(a)];
    // The index is large (|U|^2 / 2 sums): prefetch the home cell of the sum kPrefetch pairs
    // ahead so the probes overlap their cache misses (no effect on the result).
    constexpr size_t kPrefetch = 16;
    const size_t pre = n < kPrefetch ? n : kPrefetch;
    for (size_t i = 0; i < pre; ++i) p2_.prefetch(ma ^ mask_[static_cast<size_t>(xs[i])]);
    for (size_t i = 0; i < n; ++i) {
        if (i + kPrefetch < n) p2_.prefetch(ma ^ mask_[static_cast<size_t>(xs[i + kPrefetch])]);
        const Slot x = xs[i];
        Mask m = ma ^ mask_[static_cast<size_t>(x)];
        bool fresh;
        MaskTable::Cell* c = p2_.find_or_insert(m, 1, a, fresh);
        if (fresh) continue;
        Slot pm = less(a, x) ? a : x;
        if (c->a == 1) {
            Slot y = c->b;
            Slot z = slot_any(mask_[static_cast<size_t>(y)] ^ m);
            c->a = 2;
            int32_t mp = new_mpairs();
            auto& L = mpairs_[static_cast<size_t>(mp)];
            L.push_back(less(y, z) ? y : z);
            L.push_back(pm);
            adj_[static_cast<size_t>(y)].push_back(z);
            adj_[static_cast<size_t>(z)].push_back(y);
            c->b = mp;  // (mpairs_ is separate storage: the cell pointer is still valid)
        } else {
            c->a += 1;
            mpairs_[static_cast<size_t>(c->b)].push_back(pm);
        }
        adj_[static_cast<size_t>(a)].push_back(x);
        adj_[static_cast<size_t>(x)].push_back(a);
    }
}

// pairs {r, x} (x over xs[0..n)) leave the index.  adj_[r] is not edited here: once every
// pair of r has left (both calls of p2_sync), the caller clears it, which saves a linear
// search of adj_[r] per multi pair.
void ValueSet::p2_remove_value(Slot r, const Slot* xs, size_t n) {
    const Mask mr = mask_[static_cast<size_t>(r)];
    constexpr size_t kPrefetch = 16;
    const size_t pre = n < kPrefetch ? n : kPrefetch;
    for (size_t i = 0; i < pre; ++i) p2_.prefetch(mr ^ mask_[static_cast<size_t>(xs[i])]);
    for (size_t i = 0; i < n; ++i) {
        if (i + kPrefetch < n) p2_.prefetch(mr ^ mask_[static_cast<size_t>(xs[i + kPrefetch])]);
        const Slot x = xs[i];
        Mask m = mr ^ mask_[static_cast<size_t>(x)];
        MaskTable::Cell* c = p2_.find(m);
        if (c == nullptr) throw KernelError("p2_sync: missing pair sum");
        if (c->a == 1) {
            p2_.erase(c);
            continue;
        }
        int32_t cnt = c->a - 1;
        int32_t mp = c->b;
        auto& L = mpairs_[static_cast<size_t>(mp)];
        vec_discard(L, less(r, x) ? r : x);
        vec_discard(adj_[static_cast<size_t>(x)], r);
        if (cnt == 1) {
            Slot y = L[0];
            Slot z = slot_any(mask_[static_cast<size_t>(y)] ^ m);
            if (y != r) vec_discard(adj_[static_cast<size_t>(y)], z);
            if (z != r) vec_discard(adj_[static_cast<size_t>(z)], y);
            free_mpairs(mp);
            c->a = 1;
            c->b = y;
        } else {
            c->a = cnt;
        }
    }
}

void ValueSet::p2_clear() {
    p2_.reset(16);
    mpairs_.clear();
    mpairs_free_.clear();
    for (auto& a : adj_) a.clear();
}

void ValueSet::free_zombies() {
    std::vector<Slot> z;
    z.swap(p2_removed_);
    for (Slot s : z) {
        flags_[static_cast<size_t>(s)] &= static_cast<uint8_t>(~F_ZOMBIE);
        ppos_[static_cast<size_t>(s)] = -1;
        park_or_free(s);
    }
}

void ValueSet::enable_pairsums() {
    if (p2_on_) {
        free_zombies();
        for (Slot s : p2_added_) {
            flags_[static_cast<size_t>(s)] &= static_cast<uint8_t>(~F_P2ADDED);
            ppos_[static_cast<size_t>(s)] = -1;
        }
        p2_added_.clear();
    }
    p2_clear();
    p2_on_ = true;
    size_t u = alive_list_.size();
    p2_.reserve(u * (u - 1) / 2 + 16);
    std::vector<Slot> base;
    base.reserve(u);
    for (Slot s : alive_list_) {
        p2_add_value(s, base.data(), base.size());
        base.push_back(s);
    }
}

void ValueSet::disable_pairsums() {
    if (p2_on_) {
        free_zombies();
        for (Slot s : p2_added_) {
            flags_[static_cast<size_t>(s)] &= static_cast<uint8_t>(~F_P2ADDED);
            ppos_[static_cast<size_t>(s)] = -1;
        }
        p2_added_.clear();
    }
    p2_on_ = false;
    p2_clear();
    mpairs_.shrink_to_fit();
}

size_t ValueSet::p2_memory_bytes() const {
    size_t b = p2_.memory_bytes();
    for (const auto& L : mpairs_) b += L.capacity() * sizeof(Slot);
    for (const auto& L : adj_) b += L.capacity() * sizeof(Slot);
    return b;
}

// Python p2_sync: fold the pending membership changes into the index.
void ValueSet::p2_sync() {
    if (!p2_on_ || !p2_pending()) return;
    std::vector<Slot>& base = p2_base_;  // U - added
    base.clear();
    base.reserve(alive_list_.size() + p2_removed_.size());
    for (Slot s : alive_list_)
        if (!(flags_[static_cast<size_t>(s)] & F_P2ADDED)) base.push_back(s);
    // removed values leave the base one after the other
    std::vector<Slot>& zs = p2_zs_;
    zs.assign(p2_removed_.begin(), p2_removed_.end());
    for (size_t i = 0; i < zs.size(); ++i) {
        p2_remove_value(zs[i], base.data(), base.size());
        p2_remove_value(zs[i], zs.data() + i + 1, zs.size() - i - 1);
        adj_[static_cast<size_t>(zs[i])].clear();  // every pair of zs[i] has left
    }
    free_zombies();
    std::vector<Slot>& as = p2_as_;
    as.assign(p2_added_.begin(), p2_added_.end());
    for (Slot a : as) {
        p2_add_value(a, base.data(), base.size());
        base.push_back(a);
        flags_[static_cast<size_t>(a)] &= static_cast<uint8_t>(~F_P2ADDED);
        ppos_[static_cast<size_t>(a)] = -1;
    }
    p2_added_.clear();
}

// ============================================================================== level-1
std::vector<Mask> ValueSet::restrict_level1(const std::vector<Mask>* allowed) {
    std::vector<Mask> bad;
    if (allowed == nullptr) {
        l1_on_ = false;
        l1_.reset(16);
        return bad;
    }
    MaskTable t(0.5);
    for (const Mask& m : *allowed) {
        bool fresh;
        t.find_or_insert(m, 1, 0, fresh);
    }
    for (Slot s : alive_list_) {
        const Mask& m = mask_[static_cast<size_t>(s)];
        if (m.popcount() == 2 && t.get(m) == MaskTable::kEmpty) bad.push_back(m);
    }
    if (!bad.empty()) {
        std::sort(bad.begin(), bad.end());
        if (bad.size() > 8) bad.resize(8);
        return bad;
    }
    l1_ = std::move(t);
    l1_on_ = true;
    return bad;
}

// ============================================================================== check
std::string ValueSet::check() {
    std::ostringstream err;
    // slots, map, lists
    size_t alive = 0;
    for (size_t s = nslots_; s < mask_.size(); ++s)
        if (flags_[s] != 0 || freepos_[s] >= 0) return "slot beyond the high-water mark in use";
    for (size_t s = 0; s < nslots_; ++s) {
        uint8_t f = flags_[s];
        if (f & F_ALIVE) {
            ++alive;
            if (map_.get(mask_[s]) != static_cast<int32_t>(s)) return "map: alive value not mapped to its slot";
            if (apos_[s] < 0 || alive_list_[static_cast<size_t>(apos_[s])] != static_cast<Slot>(s)) return "alive list";
            if (freepos_[s] >= 0) return "alive slot on the free list";
        } else if (f & F_ZOMBIE) {
            if (!p2_on_) return "zombie without pair index";
            if (map_.get(mask_[s]) != static_cast<int32_t>(s)) return "map: zombie not mapped";
            if (lev_[s] >= 0 || par_[s] >= 0 || !kids_[s].empty() || !tri_[s].empty()) return "zombie has links";
        } else if (f & F_PARKED) {
            if (hold_[s] <= 0) return "parked slot not held";
            if (map_.get(mask_[s]) != static_cast<int32_t>(s)) return "map: parked value not mapped";
            if (lev_[s] >= 0 || par_[s] >= 0 || !kids_[s].empty() || !tri_[s].empty()) return "parked slot has links";
        } else {
            if (freepos_[s] < 0) return "lost slot (neither alive, zombie, parked nor free)";
            if (lev_[s] >= 0 || par_[s] >= 0 || !kids_[s].empty() || !tri_[s].empty()) return "free slot has links";
        }
    }
    if (alive != alive_list_.size()) return "alive count";
    {
        uint64_t d = 0;
        for (Slot s : alive_list_) d ^= member_hash(mask_[static_cast<size_t>(s)]);
        if (d != digest_) return "digest";
    }
    if (map_.size() != alive + p2_removed_.size() + nparked_) return "map size";
    for (int i = 0; i < n_; ++i) {
        Slot s = slot_of(Mask::unit(i));
        if (s != i) return "inputs missing";
        if (lev_[static_cast<size_t>(s)] != 0 || par_[static_cast<size_t>(s)] != -1) return "input level";
    }
    // triples: tri[v] == {x in U : x ^ v in U}
    for (Slot v : alive_list_) {
        size_t expect = 0;
        for (Slot x : alive_list_) {
            if (x == v) continue;
            if (slot_of(mask_[static_cast<size_t>(x)] ^ mask_[static_cast<size_t>(v)]) >= 0) ++expect;
        }
        if (expect != 2 * tri_[static_cast<size_t>(v)].size()) {
            err << "tri " << mask_str(mask_[static_cast<size_t>(v)]);
            return err.str();
        }
        for (size_t i = 0; i < tri_[static_cast<size_t>(v)].size(); ++i) {
            int32_t t = tri_[static_cast<size_t>(v)][i];
            const Triple& T = trip_[static_cast<size_t>(t)];
            int j = T.m[0] == v ? 0 : (T.m[1] == v ? 1 : (T.m[2] == v ? 2 : -1));
            if (j < 0 || T.pos[j] != static_cast<int32_t>(i)) return "triple positions";
            if (!((mask_[static_cast<size_t>(T.m[0])] ^ mask_[static_cast<size_t>(T.m[1])]) == mask_[static_cast<size_t>(T.m[2])]))
                return "triple sum";
            for (int q = 0; q < 3; ++q)
                if (!(flags_[static_cast<size_t>(T.m[q])] & F_ALIVE)) return "triple member not alive";
        }
    }
    // levels: least fixpoint of level[v] = 1 + min over recipes of max(level a, level b), <= cap
    std::vector<int32_t> L(mask_.size(), -1);
    for (int i = 0; i < n_; ++i) L[static_cast<size_t>(i)] = 0;
    bool changed = true;
    while (changed) {
        changed = false;
        for (Slot v : alive_list_) {
            if (flags_[static_cast<size_t>(v)] & F_INPUT) continue;
            int32_t best = -1;
            for_each_recipe(v, [&](Slot x, Slot y) {
                int32_t lx = L[static_cast<size_t>(x)], ly = L[static_cast<size_t>(y)];
                if (lx < 0 || ly < 0) return;
                int32_t m = 1 + (lx > ly ? lx : ly);
                if (m <= lim_ && (best < 0 || m < best)) best = m;
            });
            if (best >= 0 && (L[static_cast<size_t>(v)] < 0 || best < L[static_cast<size_t>(v)])) {
                L[static_cast<size_t>(v)] = best;
                changed = true;
            }
        }
    }
    size_t nlev = 0, ngood = 0;
    for (Slot v : alive_list_) {
        if (L[static_cast<size_t>(v)] != lev_[static_cast<size_t>(v)]) {
            err << "levels " << mask_str(mask_[static_cast<size_t>(v)]) << " expect " << L[static_cast<size_t>(v)]
                << " got " << lev_[static_cast<size_t>(v)];
            return err.str();
        }
        if (lev_[static_cast<size_t>(v)] >= 0) {
            ++nlev;
            if (flags_[static_cast<size_t>(v)] & F_TARGET) ++ngood;
        }
        if (((flags_[static_cast<size_t>(v)] & F_TARGET) != 0) != is_target_mask(mask_[static_cast<size_t>(v)]))
            return "target flag";
        if ((flags_[static_cast<size_t>(v)] & F_INPUT) || lev_[static_cast<size_t>(v)] < 0) {
            if (par_[static_cast<size_t>(v)] != -1 && !(flags_[static_cast<size_t>(v)] & F_INPUT)) return "parents";
            if ((flags_[static_cast<size_t>(v)] & F_INPUT) && par_[static_cast<size_t>(v)] != -1) return "input level";
            continue;
        }
        int32_t bl = -1;
        Slot bp = -1;
        for_each_recipe(v, [&](Slot x, Slot y) {
            int32_t lx = lev_[static_cast<size_t>(x)], ly = lev_[static_cast<size_t>(y)];
            if (lx < 0 || ly < 0) return;
            int32_t m = lx > ly ? lx : ly;
            Slot a = less(x, y) ? x : y;
            if (bl < 0 || m < bl || (m == bl && less(a, bp))) {
                bl = m;
                bp = a;
            }
        });
        if (bl < 0 || bl != lev_[static_cast<size_t>(v)] - 1) return "level/recipe";
        if (par_[static_cast<size_t>(v)] != bp) return "witness not canonical";
        if (!(mask_[static_cast<size_t>(par2_[static_cast<size_t>(v)])] == (mask_[static_cast<size_t>(v)] ^ mask_[static_cast<size_t>(bp)])))
            return "witness other operand";
    }
    if (nlev != nlev_) return "level count";
    if (ngood != ntgt_good_) return "target count";
    // kids
    for (Slot x : alive_list_) {
        const auto& ks = kids_[static_cast<size_t>(x)];
        for (size_t i = 0; i < ks.size(); ++i) {
            Slot v = ks[i];
            int j = par_[static_cast<size_t>(v)] == x ? 0 : (par2_[static_cast<size_t>(v)] == x ? 1 : -1);
            if (j < 0) return "kids";
            if (kpos_[static_cast<size_t>(v)][j] != static_cast<int32_t>(i)) return "kid positions";
        }
    }
    for (Slot v : alive_list_) {
        if (par_[static_cast<size_t>(v)] < 0) continue;
        bool a = false, b = false;
        for (Slot k : kids_[static_cast<size_t>(par_[static_cast<size_t>(v)])]) a |= k == v;
        for (Slot k : kids_[static_cast<size_t>(par2_[static_cast<size_t>(v)])]) b |= k == v;
        if (!a || !b) return "kids missing";
    }
    if (l1_on_)
        for (Slot v : alive_list_)
            if (mask_[static_cast<size_t>(v)].popcount() == 2 && l1_.get(mask_[static_cast<size_t>(v)]) == MaskTable::kEmpty)
                return "level-1 set";
    // pair index
    if (p2_on_) {
        p2_sync();
        MaskTable cnt(0.5);
        const std::vector<Slot>& all = alive_list_;
        for (size_t i = 0; i < all.size(); ++i)
            for (size_t j = i + 1; j < all.size(); ++j) {
                Mask m = mask_[static_cast<size_t>(all[i])] ^ mask_[static_cast<size_t>(all[j])];
                bool fresh;
                MaskTable::Cell* c = cnt.find_or_insert(m, 1, 0, fresh);
                if (!fresh) c->a += 1;
            }
        if (cnt.size() != p2_.size()) return "p2 size";
        std::string bad;
        cnt.for_each([&](const MaskTable::Cell& c) {
            if (!bad.empty()) return;
            const MaskTable::Cell* e = p2_.find(c.k);
            if (e == nullptr || e->a != c.a) {
                bad = "p2";
                return;
            }
            if (c.a == 1) {
                Slot r = e->b;
                if (!(flags_[static_cast<size_t>(r)] & F_ALIVE) || slot_of(mask_[static_cast<size_t>(r)] ^ c.k) < 0)
                    bad = "p2 single pair";
            } else {
                const auto& L2 = mpairs_[static_cast<size_t>(e->b)];
                if (L2.size() != static_cast<size_t>(c.a)) {
                    bad = "p2_mpairs size";
                    return;
                }
                for (Slot a : L2) {
                    Slot b = slot_of(mask_[static_cast<size_t>(a)] ^ c.k);
                    if (b < 0 || !less(a, b)) bad = "p2_mpairs";
                }
            }
        });
        if (!bad.empty()) return bad;
        for (Slot x : all) {
            size_t expect = 0;
            for (Slot y : all) {
                if (y == x) continue;
                const MaskTable::Cell* c = cnt.find(mask_[static_cast<size_t>(x)] ^ mask_[static_cast<size_t>(y)]);
                if (c != nullptr && c->a > 1) ++expect;
            }
            const auto& A = adj_[static_cast<size_t>(x)];
            if (A.size() != expect) return "p2_adj";
            for (Slot y : A) {
                const MaskTable::Cell* c = cnt.find(mask_[static_cast<size_t>(x)] ^ mask_[static_cast<size_t>(y)]);
                if (c == nullptr || c->a < 2 || !(flags_[static_cast<size_t>(y)] & F_ALIVE)) return "p2_adj";
            }
        }
    }
    return std::string();
}

}  // namespace xf
