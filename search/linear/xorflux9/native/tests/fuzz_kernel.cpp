// fuzz_kernel.cpp -- self-checking random-operation fuzzer for the native kernel (no Python).
//
// Built and run by run_fuzz.py under -fsanitize=address,undefined for each mask width.
// Every operation is followed by ValueSet::check() (all invariants recomputed from scratch);
// besides that the fuzzer checks the kernel's own algebra:
//   * pure function: the state equals a fresh ValueSet built from its sorted values with the
//     same cap (levels, canonical witnesses, live set, gates);
//   * rollback / restore are exact inverses (snapshot before == snapshot after);
//   * journal_changes() is the net difference of the value sets;
//   * valid_repairs() candidates really make the state ok() when added (and repair_candidates
//     is a superset of them); strands() agrees with a trial removal;
//   * extract() / peel() run with a PyRandom and leave a consistent state;
//   * bulk edits inside journals (dozens of adds, removals and retains before the next
//     outermost journal folds them into the pair-sum index) keep every invariant;
//   * MaskTable (filtered or not, including a one-bucket filter whose count saturates, and
//     tables large enough for the huge-page allocation) answers like a std::map.
//
//   fuzz_kernel [seconds] [seed]      (default 10 s, seed from the clock)
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <string>
#include <vector>

#include "../kernel.hpp"

using namespace xf;

namespace {

struct Rng {
    uint64_t s;
    uint64_t next() {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        return s;
    }
    uint64_t below(uint64_t n) { return n ? next() % n : 0; }
    double unit() { return (next() >> 11) * (1.0 / 9007199254740992.0); }
};

[[noreturn]] void die(const std::string& what, uint64_t seed, long op) {
    std::fprintf(stderr, "FUZZ FAILURE (seed %llu, op %ld): %s\n", static_cast<unsigned long long>(seed), op,
                 what.c_str());
    std::exit(1);
}

struct Snap {
    std::map<Mask, std::pair<int, Mask>> lv;  // value -> (level, witness operand or 0)
    bool ok;
    int depth;
    int64_t count;
    bool operator==(const Snap& o) const { return lv == o.lv && ok == o.ok && depth == o.depth && count == o.count; }
};

Snap snap(const ValueSet& v) {
    Snap s;
    for (Slot x : v.alive_slots()) {
        Mask p = v.par(x) >= 0 ? v.mask(v.par(x)) : Mask::zero();
        s.lv[v.mask(x)] = {v.level(x), p};
    }
    s.ok = v.ok();
    s.depth = v.depth();
    s.count = v.count();
    return s;
}

std::vector<Mask> values_of(ValueSet& v) {
    std::vector<Mask> out;
    for (Slot s : v.sorted_values()) out.push_back(v.mask(s));
    return out;
}

Mask rand_mask(Rng& r, int n) {
    Mask m = Mask::zero();
    for (int i = 0; i < n; ++i)
        if (r.next() & 1) m.set(i);
    return m;
}

// MaskTable against std::map: random insert / find_or_insert / erase / get / find / clear /
// reset / reserve, with the membership filter off, on, or pinned to one bucket (every count
// saturates once 255 keys share it, and must stay conservative after erasures); then, half
// the time, a fill of hundreds of keys drained in random order.
void fuzz_table(Rng& r, uint64_t seed, long& op) {
    const int mode = static_cast<int>(r.below(3));
    MaskTable t(r.below(2) ? 0.5 : 0.7);
    if (mode == 1) t.enable_filter();
    if (mode == 2) t.enable_filter(1);
    std::map<Mask, std::pair<int32_t, int32_t>> ref;
    const int bits = 6 + static_cast<int>(r.below(static_cast<uint64_t>(kMaxBits - 5)));
    const int nops = 200 + static_cast<int>(r.below(2000));
    auto key = [&]() {
        if (!ref.empty() && r.below(3) == 0) {
            auto it = ref.begin();
            std::advance(it, static_cast<long>(r.below(ref.size())));
            return it->first;
        }
        return rand_mask(r, bits);
    };
    for (int i = 0; i < nops; ++i) {
        ++op;
        uint64_t k = r.below(100);
        Mask m = key();
        auto it = ref.find(m);
        if (k < 35) {
            bool fresh;
            MaskTable::Cell* c = t.find_or_insert(m, static_cast<int32_t>(i), -i, fresh);
            if (fresh != (it == ref.end())) die("MaskTable find_or_insert: fresh", seed, op);
            if (fresh) ref[m] = {i, -i};
            else if (c->a != it->second.first) die("MaskTable find_or_insert: cell", seed, op);
        } else if (k < 50) {
            if (it == ref.end()) {
                t.insert(m, i, i + 1);
                ref[m] = {i, i + 1};
            }
        } else if (k < 75) {
            bool e = t.erase(m);
            if (e != (it != ref.end())) die("MaskTable erase", seed, op);
            if (e) ref.erase(it);
        } else if (k < 97) {
            int32_t g = t.get(m);
            const MaskTable::Cell* c = static_cast<const MaskTable&>(t).find(m);
            if (it == ref.end()) {
                if (g != MaskTable::kEmpty || c != nullptr) die("MaskTable: absent key found", seed, op);
            } else if (g != it->second.first || c == nullptr || c->b != it->second.second) {
                die("MaskTable: present key lost", seed, op);
            }
        } else if (k < 98) {
            t.clear();
            ref.clear();
        } else if (k < 99) {
            t.reset(r.below(64));
            ref.clear();
        } else {
            // occasionally large enough (>= 4 MiB of cells) for the huge-page allocation
            t.reserve(r.below(8) == 0 ? 300000 : r.below(4096));
        }
        if (t.size() != ref.size()) die("MaskTable size", seed, op);
    }
    // fill then drain: push a (possibly one-bucket) filter count past saturation, then erase
    // the keys in random order; every remaining key must still be found
    if (r.below(2)) {
        const int fill = 200 + static_cast<int>(r.below(500));
        for (int i = 0; i < fill; ++i) {
            Mask m = rand_mask(r, kMaxBits);
            if (ref.count(m)) continue;
            t.insert(m, i, i);
            ref[m] = {i, i};
        }
        std::vector<Mask> keys;
        for (const auto& kv : ref) keys.push_back(kv.first);
        for (size_t i = keys.size(); i > 1; --i) std::swap(keys[i - 1], keys[r.below(i)]);
        for (size_t i = 0; i < keys.size(); ++i) {
            ++op;
            if (!t.erase(keys[i])) die("MaskTable drain: erase", seed, op);
            ref.erase(keys[i]);
            if (i + 1 < keys.size()) {
                const Mask& q = keys[i + 1 + r.below(keys.size() - i - 1)];
                if (t.get(q) != ref[q].first) die("MaskTable drain: present key lost", seed, op);
            }
        }
    }
    size_t seen = 0;
    t.for_each([&](const MaskTable::Cell& c) {
        auto f = ref.find(c.k);
        if (f == ref.end() || f->second.first != c.a) die("MaskTable for_each", seed, op);
        ++seen;
    });
    if (seen != ref.size()) die("MaskTable for_each count", seed, op);
}

struct Fuzzer {
    Rng r;
    uint64_t seed;
    long op = 0;
    int n = 0;
    std::vector<Mask> rows;
    int cap = -1;
    ValueSet* vs = nullptr;
    std::vector<JournalRef> js;
    std::vector<Snap> jsnap;

    void verify(const char* where) {
        ++op;
        std::string e = vs->check();
        if (!e.empty()) die(std::string(where) + ": check: " + e, seed, op);
        bool targets_in = true;  // a fresh build always puts the targets into U
        for (const Mask& t : vs->targets()) targets_in &= vs->contains(t);
        if (targets_in && r.below(4) == 0) {
            ValueSet fresh(n, rows, values_of(*vs), cap, false);
            if (!(snap(fresh) == snap(*vs))) die(std::string(where) + ": not a pure function of (U, cap)", seed, op);
            std::vector<std::pair<int32_t, int32_t>> g1, g2;
            std::vector<int32_t> o1, o2;
            if (vs->ok()) {
                vs->gates(g1, o1);
                fresh.gates(g2, o2);
                if (g1 != g2 || o1 != o2) die(std::string(where) + ": gates differ from a fresh build", seed, op);
                if (vs->size() != fresh.size()) die("size", seed, op);
            }
        }
    }

    Mask pick_value() {
        std::vector<Mask> U = values_of(*vs);
        uint64_t k = r.below(10);
        if (U.size() >= 2 && k < 5) return U[r.below(U.size())] ^ U[r.below(U.size())] ^ (k < 2 ? Mask::unit(static_cast<int>(r.below(n))) : Mask::zero());
        if (!U.empty() && k < 7) return U[r.below(U.size())];
        if (k == 7) return Mask::unit(static_cast<int>(r.below(n)));
        return rand_mask(r, n);
    }

    void run(double seconds) {
        auto t0 = std::chrono::steady_clock::now();
        long cases = 0;
        while (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() < seconds) {
            if (r.below(16) == 0) fuzz_table(r, seed, op);
            else one_case();
            ++cases;
        }
        std::printf("fuzz_kernel: %d words, %ld cases, %ld ops, seed %llu: OK\n", kWords, cases, op,
                    static_cast<unsigned long long>(seed));
    }

    void one_case() {
        n = 3 + static_cast<int>(r.below(r.below(4) == 0 ? static_cast<uint64_t>(kMaxBits - 2) : 11));
        rows.clear();
        int m = 1 + static_cast<int>(r.below(static_cast<uint64_t>(std::min(n, 12)) + 2));
        for (int i = 0; i < m; ++i) {
            uint64_t k = r.below(12);
            if (k == 0) rows.push_back(Mask::zero());
            else if (k == 1) rows.push_back(Mask::unit(static_cast<int>(r.below(n))));
            else if (k == 2 && !rows.empty()) rows.push_back(rows[r.below(rows.size())]);
            else if (n > 16) {
                Mask t = Mask::zero();
                int w = 2 + static_cast<int>(r.below(5));
                for (int b = 0; b < w; ++b) t.set(static_cast<int>(r.below(n)));
                rows.push_back(t);
            } else {
                rows.push_back(rand_mask(r, n));
            }
        }
        std::vector<Mask> vals;
        int nv = static_cast<int>(r.below(static_cast<uint64_t>(2 * std::min(n, 12))));
        for (int i = 0; i < nv; ++i) {
            if (n > 16 && !rows.empty()) vals.push_back(rows[r.below(rows.size())] ^ Mask::unit(static_cast<int>(r.below(n))));
            else vals.push_back(rand_mask(r, n));
        }
        static const int caps[] = {-1, -1, 1, 2, 3, 4, 6};
        cap = caps[r.below(7)];
        ValueSet v(n, rows, vals, cap, r.below(2) == 0);
        vs = &v;
        js.clear();
        jsnap.clear();
        verify("build");
        int steps = 10 + static_cast<int>(r.below(80));
        for (int i = 0; i < steps; ++i) step();
        while (!js.empty()) {
            vs->rollback(js.back());
            js.pop_back();
            if (!(snap(*vs) == jsnap.back())) die("final rollback not exact", seed, op);
            jsnap.pop_back();
            verify("final rollback");
        }
        vs = nullptr;
    }

    // Many edits under one journal (as an LNS bank and rebuild does): dozens of adds, then
    // removals or a retain, repair queries in between; the pending pair-index changes pile up
    // past the repair_candidates sync threshold (64) unless an outer journal is open.
    void bulk() {
        if (js.size() >= 5) return;
        jsnap.push_back(snap(*vs));
        js.push_back(vs->journal());
        int adds = 5 + static_cast<int>(r.below(70));
        for (int i = 0; i < adds; ++i) vs->add(pick_value());
        verify("bulk add");
        std::vector<Slot> stuck;
        for (Slot s : vs->alive_slots())
            if (!vs->realized(s)) stuck.push_back(s);
        std::vector<Mask> cands;
        vs->repair_candidates(stuck, nullptr, 0, cands);
        std::vector<Mask> U = values_of(*vs);
        if (r.below(2)) {
            std::vector<Mask> D;
            for (const Mask& x : U)
                if (r.below(3) == 0) D.push_back(x);
            vs->remove(D.data(), D.size());
            verify("bulk remove");
        } else {
            TempMaskSet keep;
            for (const Mask& x : U)
                if (r.below(3)) keep.insert(x);
            vs->retain(keep);
            vs->trim();
            verify("bulk retain");
        }
        stuck.clear();
        for (Slot s : vs->alive_slots())
            if (!vs->realized(s)) stuck.push_back(s);
        std::vector<Mask> valid;
        vs->valid_repairs(stuck, nullptr, 0, valid, nullptr);
        if (r.below(2)) {
            vs->rollback(js.back());
            if (!(snap(*vs) == jsnap.back())) die("bulk rollback not exact", seed, op);
        } else {
            vs->commit(js.back());
        }
        js.pop_back();
        jsnap.pop_back();
        verify("bulk close");
    }

    void step() {
        uint64_t k = r.below(100);
        if (k < 22) {
            Mask w = pick_value();
            vs->add(w);
            verify("add");
        } else if (k < 34) {
            std::vector<Mask> U = values_of(*vs);
            std::vector<Mask> D;
            for (const Mask& x : U)
                if (r.below(4) == 0) D.push_back(x);
            if (r.below(5) == 0) D.push_back(rand_mask(r, n));
            Snap before = snap(*vs);
            UndoRef u = vs->remove(D.data(), D.size());
            verify("remove");
            if (r.below(2) == 0) {
                vs->restore(u);
                if (!(snap(*vs) == before)) die("restore not exact", seed, op);
                verify("restore");
            } else if (!vs->journaling()) {
                vs->release(u);  // a C++ caller must restore or release a depth-0 removal
                verify("release");
            }
        } else if (k < 40) {
            vs->trim();
            verify("trim");
        } else if (k < 50) {
            if (js.size() < 5) {
                jsnap.push_back(snap(*vs));
                js.push_back(vs->journal());
                verify("journal");
            }
        } else if (k < 60) {
            if (!js.empty()) {
                size_t i = r.below(3) ? js.size() - 1 : r.below(js.size());
                std::vector<Mask> added, removed;
                vs->journal_changes(js[i], added, removed);
                // net changes == set difference against the snapshot
                std::vector<Mask> now = values_of(*vs);
                const Snap& old = jsnap[i];
                size_t na = 0, nr = 0;
                for (const Mask& x : now)
                    if (!old.lv.count(x)) ++na;
                for (const auto& kv : old.lv)
                    if (!vs->contains(kv.first)) ++nr;
                if (na != added.size() || nr != removed.size()) die("journal_changes", seed, op);
                if (r.below(2)) {
                    vs->rollback(js[i]);
                    if (!(snap(*vs) == jsnap[i])) die("rollback not exact", seed, op);
                } else {
                    vs->commit(js[i]);
                }
                js.resize(i);
                jsnap.resize(i);
                verify("close");
            }
        } else if (k < 70) {
            std::vector<Slot> stuck;
            for (Slot s : vs->alive_slots())
                if (!vs->realized(s)) stuck.push_back(s);
            std::vector<Mask> cands, valid;
            vs->repair_candidates(stuck, nullptr, 0, cands);
            ValueSet::PartnerMap pm;
            pm.clear();
            vs->valid_repairs(stuck, nullptr, 0, valid, &pm);
            bool absent = false;  // a removed target: its only repair is itself (no candidates)
            for (const Mask& t : vs->targets()) absent |= !vs->contains(t);
            for (const Mask& w : valid) {
                if (absent) break;
                bool found = false;
                for (const Mask& c : cands) found |= c == w;
                if (!found) die("valid repair outside the candidates", seed, op);
            }
            if (!valid.empty()) {
                Mask w = valid[r.below(valid.size())];
                size_t kk = 0;
                const Mask* ps = pm.get(w, kk);
                JournalRef j = vs->journal();
                bool added = ps ? vs->add(w, ps, kk) : vs->add(w);
                if (!added && !vs->level1_restricted()) die("valid repair not addable", seed, op);
                if (added && !vs->ok()) die("valid repair does not make the state ok", seed, op);
                if (r.below(2)) vs->rollback(j);
                else vs->commit(j);
            }
            verify("repair");
        } else if (k < 76) {
            std::vector<Mask> U = values_of(*vs);
            if (!U.empty()) {
                Mask v = U[r.below(U.size())];
                Slot s = vs->slot_of(v);
                bool st = vs->strands(s, 0, nullptr);
                bool stt = vs->strands(s, 1, nullptr);
                // trial removal without cap semantics is not identical (strands is cap-free);
                // with no cap it must agree exactly
                if (cap < 0 && !vs->is_input(s)) {
                    std::vector<Slot> before_stuck;
                    for (Slot x : vs->alive_slots())
                        if (!vs->realized(x)) before_stuck.push_back(x);
                    if (before_stuck.empty()) {
                        JournalRef j = vs->journal();
                        UndoRef u = vs->remove(&v, 1);
                        bool any = vs->undo_stuck_count(u) > 0;
                        bool tgt = vs->undo_stuck_has_target(u);
                        vs->rollback(j);
                        if (any != st || tgt != stt) die("strands disagrees with a trial removal", seed, op);
                    }
                }
                verify("strands");
            }
        } else if (k < 84) {
            PyRandom pr;
            pr.seed_u64(r.next());
            std::vector<Slot> out;
            std::vector<double> cost(vs->slot_capacity() + 1, 1.0);
            for (double& c : cost) c = static_cast<double>(r.below(4));
            double noise = r.below(2) ? 0.0 : r.unit();
            bool okk = vs->extract([&](Slot s) { return cost[static_cast<size_t>(s)]; }, pr, noise, out);
            if (okk != vs->ok()) die("extract result vs ok()", seed, op);
            if (okk) {
                // the extracted values plus inputs realize every target (cap-free check)
                std::vector<Mask> vals;
                for (Slot s : out) vals.push_back(vs->mask(s));
                ValueSet sub(n, rows, vals, -1, false);
                if (!sub.ok()) die("extract result does not realize the targets", seed, op);
            }
            verify("extract");
        } else if (k < 88) {
            PyRandom pr;
            pr.seed_u64(r.next());
            Budget b;
            Budget* bp = nullptr;
            if (r.below(2)) {
                b.has_limit = true;
                b.limit = static_cast<int64_t>(r.below(30));
                b.check_every = 1 + static_cast<int64_t>(r.below(8));
                b.next_check = b.check_every;
                bp = &b;
            }
            bool was_ok = vs->ok();
            vs->peel(pr, bp);
            if (was_ok && !vs->ok()) die("peel broke ok()", seed, op);
            verify("peel");
        } else if (k < 90) {
            bulk();
        } else if (k < 92) {
            if (r.below(2)) vs->enable_pairsums();
            else vs->disable_pairsums();
            verify("pairsums");
        } else if (k < 95) {
            if (js.empty()) {
                if (r.below(3) == 0) {
                    vs->restrict_level1(nullptr);
                } else {
                    std::vector<Mask> allowed;
                    for (const Mask& x : values_of(*vs))
                        if (x.popcount() == 2) allowed.push_back(x);
                    for (int i = 0; i < 4; ++i) {
                        Mask x = Mask::unit(static_cast<int>(r.below(n))) ^ Mask::unit(static_cast<int>(r.below(n)));
                        if (x.popcount() == 2) allowed.push_back(x);
                    }
                    std::vector<Mask> bad = vs->restrict_level1(&allowed);
                    if (!bad.empty()) die("restrict_level1 rejected the current level-1 set", seed, op);
                }
                verify("level1");
            }
        } else {
            std::vector<Mask> U = values_of(*vs);
            TempMaskSet keep;
            for (const Mask& x : U)
                if (r.below(2)) keep.insert(x);
            Snap before = snap(*vs);
            UndoRef u = vs->retain(keep);
            verify("retain");
            if (r.below(2)) {
                vs->restore(u);
                if (!(snap(*vs) == before)) die("restore after retain not exact", seed, op);
            } else if (!vs->journaling()) {
                vs->release(u);
            }
            verify("retain/restore");
        }
    }
};

}  // namespace

int main(int argc, char** argv) {
    double seconds = argc > 1 ? std::atof(argv[1]) : 10.0;
    uint64_t seed = argc > 2 ? std::strtoull(argv[2], nullptr, 10)
                             : static_cast<uint64_t>(std::chrono::steady_clock::now().time_since_epoch().count());
    Fuzzer f;
    f.seed = seed;
    f.r.s = seed * 0x9E3779B97F4A7C15ULL + 1;
    try {
        f.run(seconds);
    } catch (const std::exception& e) {
        die(std::string("exception: ") + e.what(), seed, f.op);
    }
    return 0;
}
