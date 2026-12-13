"""Differential tests: the native kernel (``native/``) against ``core/valueset.py``.

Every test runs the same random operation sequence on a Python ``ValueSet`` and a native one
and compares every observable after every operation: values, key, ok, depth, count, size,
live, gates, level/par/kids/tri, return values (Undo.removed in order, Undo.stuck,
repair_candidates, valid_repairs and its partner map, unlocks, strands, extract, peel), the
random.Random state after extract/peel, the Budget after peel, exceptions, and the native
``check()``.  Targets: random maps (n 3..12, with unit, zero and repeated rows), the real maps
aes-mixcolumns, joltik, fox-mu4 and aes-invmixcolumns from their seeds, caps None / small
(stuck values) / large, pair-sum index on/off, level-1 restriction on/off, and all three
module widths (64/128/256-bit masks, incl. n > 64 and n > 128).

``XF9_FUZZ=N`` multiplies the number of random sequences by N (long fuzz runs);
``XF9_FUZZ_SEED`` changes the base seed.  Skipped (with the loader's reason) when the native
module cannot be built or loaded.
"""
import os
import random
import time
import unittest
import zlib

from xorflux9.core.budget import Budget
from xorflux9.core.target import load_target
from xorflux9.core.valueset import ValueSet
from xorflux9.core import native_state
from xorflux9.tests import fixtures

FUZZ = int(os.environ.get('XF9_FUZZ', '1') or 1)
BASE_SEED = int(os.environ.get('XF9_FUZZ_SEED', '0') or 0)


def _module(n):
    mod, why = native_state.load(n)
    return mod, why


MODS = {}
for _w, _n in ((1, 8), (2, 100), (4, 200)):
    MODS[_w] = _module(_n)


def need(width=1):
    mod, why = MODS[width]
    if mod is None:
        raise unittest.SkipTest('native kernel unavailable: %s' % why)
    return mod


# ------------------------------------------------------------------------------ comparison
class Mismatch(AssertionError):
    pass


def snapshot_py(P, full=True):
    out = {'values': P.values(), 'key': P.key(), 'ok': P.ok(), 'depth': P.depth(),
           'count': P.count(), 'size': P.size(), 'live': P.live(),
           'l1allow': P.l1allow, 'pairsums': P.p2 is not None}
    if out['ok']:
        out['gates'] = P.gates()
    if full:
        out['level'] = dict(P.level)
        out['par'] = dict(P.par)
        out['kids'] = {k: set(v) for k, v in P.kids.items()}
        out['tri'] = {k: set(v) for k, v in P.tri.items()}
    return out


def snapshot_native(N, full=True):
    out = {'values': N.values(), 'key': N.key(), 'ok': N.ok(), 'depth': N.depth(),
           'count': N.count(), 'size': N.size(), 'live': N.live(),
           'l1allow': N.l1allow, 'pairsums': N.pairsums}
    if out['ok']:
        out['gates'] = N.gates()
    if full:
        out['level'] = N.level_dict()
        out['par'] = N.par_dict()
        out['kids'] = N.kids_dict()
        out['tri'] = N.tri_dict()
    return out


def compare_states(P, N, where, full=True):
    a = snapshot_py(P, full)
    b = snapshot_native(N, full)
    if a != b:
        diff = [k for k in a if a.get(k) != b.get(k)]
        detail = {k: (a.get(k), b.get(k)) for k in diff if k not in ('kids', 'tri', 'level', 'par')}
        for k in ('level', 'par', 'kids', 'tri'):
            if k in diff:
                ka, kb = a[k], b[k]
                detail[k] = {v: (ka.get(v), kb.get(v)) for v in set(ka) | set(kb)
                             if ka.get(v) != kb.get(v)}
        raise Mismatch('%s: state differs in %s: %r' % (where, diff, detail))
    try:
        N.check()
    except AssertionError as e:
        raise Mismatch('%s: native check() failed: %s' % (where, e))


def same(where, a, b):
    if a != b:
        raise Mismatch('%s: python %r != native %r' % (where, a, b))


def both(where, fp, fn):
    """Run fp() and fn(); both must return equal values or raise the same exception type."""
    ea = eb = None
    ra = rb = None
    try:
        ra = fp()
    except (ValueError, KeyError, TypeError, IndexError) as e:
        ea = e
    try:
        rb = fn()
    except (ValueError, KeyError, TypeError, IndexError) as e:
        eb = e
    if (ea is None) != (eb is None) or (ea is not None and type(ea) is not type(eb)):
        raise Mismatch('%s: python %r / %r, native %r / %r' % (where, ra, ea, rb, eb))
    if ea is None:
        same(where, ra, rb)
    return ra, rb, ea


# ------------------------------------------------------------------------------ the driver
class Pair:
    """A Python and a native ValueSet driven in lockstep."""

    def __init__(self, mod, n, rows, values, cap, pairsums, rnd, full_every=1):
        self.n = n
        self.P = ValueSet(n, rows, values, cap=cap, pairsums=pairsums)
        self.N = mod.ValueSet(n, rows, values, cap=cap, pairsums=pairsums)
        self.rnd = rnd
        self.journals = []        # (python journal, native journal)
        self.undos = []           # stack of (python undo, native undo, journal depth at removal)
        self.ops = 0
        self.full_every = full_every
        self.log = []
        self.check('init')

    def check(self, where, force_full=False):
        self.ops += 1
        full = force_full or self.ops % self.full_every == 0
        compare_states(self.P, self.N, where, full)

    # random values -------------------------------------------------------------------
    def members(self):
        return self.P.values()

    def rand_mask(self):
        r = self.rnd
        U = self.members()
        k = r.random()
        if k < 0.30 or len(U) < 2:
            return r.getrandbits(self.n)
        if k < 0.65:
            a, b = r.choice(U + list(self.P.inputs)), r.choice(U + list(self.P.inputs))
            return a ^ b
        if k < 0.75:
            return r.choice(U)
        if k < 0.80:
            return r.choice(self.P.inputs)
        if k < 0.83:
            return 0
        if k < 0.90 and self.P.targets:
            return r.choice(self.P.targets)
        a, b, c = (r.choice(U + list(self.P.inputs)) for _ in range(3))
        return a ^ b ^ c

    def rand_subset(self, pool, p=None):
        r = self.rnd
        if not pool:
            return []
        p = p if p is not None else r.choice((0.05, 0.2, 0.5))
        out = [v for v in pool if r.random() < p]
        if not out:
            out = [r.choice(pool)]
        return out

    def stuck(self):
        return sorted(v for v in self.P.tri if v not in self.P.level)

    # operations ----------------------------------------------------------------------
    def op_add(self):
        w = self.rand_mask()
        both('add(%d)' % w, lambda: self.P.add(w), lambda: self.N.add(w))
        self.undos.clear()
        self.check('add(%d)' % w)

    def op_add_partners(self):
        w = self.rand_mask()
        if w in self.P.tri or w == 0:
            return
        partners = set(self.P.tri)          # a superset of the true partners
        if self.rnd.random() < 0.5:
            partners = {x for x in self.P.tri if x ^ w in self.P.tri} | set(
                self.rand_subset(list(self.P.tri), 0.1))
        both('add(%d, partners)' % w, lambda: self.P.add(w, partners),
             lambda: self.N.add(w, set(partners)))
        self.undos.clear()
        self.check('add partners')

    def _remove(self, kind):
        r = self.rnd
        U = self.members()
        if kind == 'retain':
            keep = set(self.rand_subset(U, r.choice((0.3, 0.6, 0.9))))
            up = self.P.retain(keep)
            un = self.N.retain(keep)
            # Python orders retain's removals by its dict insertion history (tri order), the
            # native kernel ascending: compare as sets (v8 ambiguity, see native/README.md)
            same('retain removed', sorted(up.removed), sorted(un.removed))
        else:
            pool = U + list(self.P.inputs[:2]) + [r.getrandbits(self.n)]
            vals = self.rand_subset(pool)
            r.shuffle(vals)
            if r.random() < 0.3:
                vals = vals + vals[:2]
            arg = set(vals) if r.random() < 0.3 else vals
            up = self.P.remove(arg)
            un = self.N.remove(arg)
            same('remove removed', up.removed, un.removed)
        same('undo stuck', up.stuck, un.stuck)
        self.undos.append((up, un, len(self.journals)))
        self.check(kind)

    def op_remove(self):
        self._remove('remove')

    def op_retain(self):
        self._remove('retain')

    def op_restore(self):
        if not self.undos:
            return
        up, un, depth = self.undos.pop()
        if depth != len(self.journals):
            self.undos.clear()
            return
        self.P.restore(up)
        self.N.restore(un)
        self.check('restore')

    def op_trim(self):
        self.P.trim()
        self.N.trim()
        self.undos.clear()
        self.check('trim')

    def op_journal(self):
        if len(self.journals) >= 4:
            return
        self.journals.append((self.P.journal(), self.N.journal()))
        self.undos.clear()
        self.check('journal')

    def op_close(self):
        if not self.journals:
            return
        r = self.rnd
        i = len(self.journals) - 1 if r.random() < 0.7 else r.randrange(len(self.journals))
        jp, jn = self.journals[i]
        same('changes', jp.changes(), jn.changes())
        if r.random() < 0.5:
            self.P.rollback(jp)
            self.N.rollback(jn)
            what = 'rollback'
        else:
            self.P.commit(jp)
            self.N.commit(jn)
            what = 'commit'
        del self.journals[i:]
        for jp2, jn2 in self.journals:
            same('open', jp2.open, jn2.open)
        same('closed', jp.open, jn.open)
        self.undos.clear()
        self.check(what)

    def op_repair(self):
        r = self.rnd
        stuck = self.stuck()
        if r.random() < 0.3:
            stuck = stuck + self.rand_subset(self.members(), 0.05)
        if r.random() < 0.2:
            stuck = stuck[:max(1, len(stuck) // 2)]
        forbid = set(self.rand_subset(self.members() + [self.rand_mask() for _ in range(5)],
                                      0.1)) if r.random() < 0.3 else ()
        both('repair_candidates', lambda: self.P.repair_candidates(stuck, forbid),
             lambda: self.N.repair_candidates(stuck, forbid))
        pp, pn = {}, {}
        with_partners = r.random() < 0.5
        both('valid_repairs',
             lambda: self.P.valid_repairs(stuck, forbid, pp if with_partners else None),
             lambda: self.N.valid_repairs(stuck, forbid, pn if with_partners else None))
        same('valid_repairs partners', pp, pn)
        self.check('repairs')
        if pp and r.random() < 0.5:
            w = r.choice(sorted(pp))
            both('add repair', lambda: self.P.add(w, pp[w]), lambda: self.N.add(w, pn[w]))
            self.undos.clear()
            self.check('add repair')

    def op_unlocks(self):
        r = self.rnd
        stuck = self.stuck()
        if not stuck:
            return
        for _ in range(3):
            w = self.rand_mask()
            if w in self.P.tri or w == 0:
                continue
            both('unlocks(%d)' % w, lambda: self.P.unlocks(w, set(stuck)),
                 lambda: self.N.unlocks(w, set(stuck)))

    def op_strands(self):
        r = self.rnd
        U = self.members()
        if not U:
            return
        for _ in range(4):
            v = r.choice(U) if r.random() < 0.95 else r.getrandbits(self.n)
            k = r.random()
            if k < 0.4:
                both('strands', lambda: self.P.strands(v), lambda: self.N.strands(v))
            elif k < 0.8:
                both('strands tset', lambda: self.P.strands(v, self.P.tset),
                     lambda: self.N.strands(v, self.N.tset))
            else:
                among = set(self.rand_subset(U, 0.2))
                both('strands among', lambda: self.P.strands(v, among),
                     lambda: self.N.strands(v, among))
        self.check('strands', force_full=False)

    def op_extract(self):
        r = self.rnd
        cost = {}
        if r.random() < 0.6:
            for v in self.rand_subset(self.members(), 0.3):
                cost[v] = r.choice((0, 0.5, 1, 2, 3.25))
        noise = r.choice((0.0, 0.0, 0.1, 0.5, 1.0))
        seed = r.getrandbits(32)
        r1, r2 = random.Random(seed), random.Random(seed)
        if r.random() < 0.3:
            r1.random(), r2.random()
        a = self.P.extract(cost, r1, noise)
        b = self.N.extract(cost, r2, noise)
        same('extract', a, b)
        same('extract rng', r1.getstate(), r2.getstate())

    def op_peel(self):
        r = self.rnd
        seed = r.getrandbits(32)
        r1, r2 = random.Random(seed), random.Random(seed)
        budget = r.random() < 0.5
        b1 = b2 = None
        if budget:
            limit = r.choice((1, 5, 20, None))
            every = r.choice((1, 3, 64))
            b1, b2 = Budget(limit, None, None, every), Budget(limit, None, None, every)
            if r.random() < 0.3:
                b1.tick(2), b2.tick(2)
        a = self.P.peel(r1, b1)
        b = self.N.peel(r2, b2)
        same('peel', a, b)
        same('peel rng', r1.getstate(), r2.getstate())
        if budget:
            same('peel budget', (b1.used, b1._next_check, b1._expired, b1.exhausted()),
                 (b2.used, b2._next_check, b2._expired, b2.exhausted()))
        self.undos.clear()
        self.check('peel')

    def op_pairsums(self):
        if self.rnd.random() < 0.5:
            self.P.enable_pairsums()
            self.N.enable_pairsums()
        else:
            self.P.disable_pairsums()
            self.N.disable_pairsums()
        self.undos.clear()
        self.check('pairsums')

    def op_level1(self):
        r = self.rnd
        if self.journals:
            return          # rollback / restore re-insert unrestricted (as in Python)
        self.undos.clear()
        if r.random() < 0.3:
            self.P.restrict_level1(None)
            self.N.restrict_level1(None)
        else:
            cur = [v for v in self.P.tri if v.bit_count() == 2]
            extra = [(1 << i) | (1 << j) for i in range(self.n) for j in range(i)]
            allowed = set(cur if r.random() < 0.8 else self.rand_subset(cur, 0.7))
            allowed |= set(self.rand_subset(extra, r.choice((0.0, 0.2, 0.6))))
            both('restrict_level1', lambda: self.P.restrict_level1(allowed),
                 lambda: self.N.restrict_level1(allowed))
        self.check('level1')

    def op_queries(self):
        # read-only extras: membership-independent queries must agree
        both('depth', self.P.depth, self.N.depth)
        if self.P.ok():
            same('gates', self.P.gates(), self.N.gates())

    OPS = (('add', 18), ('add_partners', 4), ('remove', 12), ('retain', 2), ('restore', 8),
           ('trim', 4), ('journal', 7), ('close', 7), ('repair', 7), ('unlocks', 3),
           ('strands', 4), ('extract', 4), ('peel', 2), ('pairsums', 1), ('level1', 1),
           ('queries', 1))

    def run(self, steps):
        names = [n for n, _ in self.OPS]
        weights = [w for _, w in self.OPS]
        for _ in range(steps):
            name = self.rnd.choices(names, weights)[0]
            self.log.append(name)
            getattr(self, 'op_' + name)()
        while self.journals:
            jp, jn = self.journals.pop()
            self.P.rollback(jp)
            self.N.rollback(jn)
            self.check('final rollback', force_full=True)


def random_rows(rnd, n):
    m = rnd.randint(1, n + 2)
    rows = []
    for _ in range(m):
        k = rnd.random()
        if k < 0.08:
            rows.append(0)
        elif k < 0.18:
            rows.append(1 << rnd.randrange(n))
        elif k < 0.25 and rows:
            rows.append(rnd.choice(rows))
        else:
            rows.append(rnd.getrandbits(n))
    return rows


def run_random(case, mod, seed, n=None, steps=None):
    rnd = random.Random(seed)
    n = n or rnd.randint(3, 12)
    rows = random_rows(rnd, n)
    values = [rnd.getrandbits(n) for _ in range(rnd.randint(0, 3 * n))]
    cap = rnd.choice((None, None, 1, 2, 3, 4, 6))
    pairs = rnd.random() < 0.5
    pair = Pair(mod, n, rows, values, cap, pairs, rnd)
    if rnd.random() < 0.2:
        pair.op_level1()
    try:
        pair.run(steps or rnd.randint(10, 60))
    except (Mismatch, RuntimeError, ValueError, KeyError) as e:
        case.fail('seed %d (n=%d cap=%s pairsums=%s, ops %s): %s'
                  % (seed, n, cap, pairs, pair.log[-8:], e))


# ------------------------------------------------------------------------------ tests
class ConstructorTest(unittest.TestCase):
    def setUp(self):
        self.mod = need(1)

    def check_same_error(self, *args, **kw):
        with self.assertRaises(ValueError) as a:
            ValueSet(*args, **kw)
        with self.assertRaises(ValueError) as b:
            self.mod.ValueSet(*args, **kw)
        self.assertEqual(str(a.exception), str(b.exception))

    def test_validation(self):
        self.check_same_error(0, [1])
        self.check_same_error(-3, [1])
        self.check_same_error(True, [1])
        self.check_same_error(3.0, [1])
        self.check_same_error(3, [1], cap=-1)
        self.check_same_error(3, [1], cap=1.5)
        self.check_same_error(3, [8])
        self.check_same_error(3, [-1])
        self.check_same_error(3, [3], values=[9])
        self.check_same_error(3, [3], values=[-5])

    def test_attributes(self):
        P = ValueSet(5, [3, 0, 1, 3, 7, 16], [5, 0, 2, 6], cap=2)
        N = self.mod.ValueSet(5, [3, 0, 1, 3, 7, 16], [5, 0, 2, 6], cap=2)
        for name in ('n', 'inputs', 'iset', 'rows', 'targets', 'tset', 'cap', 'l1allow'):
            self.assertEqual(getattr(P, name), getattr(N, name), name)
            self.assertEqual(type(getattr(P, name)), type(getattr(N, name)), name)
        compare_states(P, N, 'attributes')

    def test_wide_values_rejected(self):
        with self.assertRaises(ValueError):
            self.mod.ValueSet(70, [3])

    def test_undo_and_journal_objects(self):
        N = self.mod.ValueSet(4, [3, 12, 15], [5])
        j = N.journal()
        u = N.remove([3, 5, 99])
        self.assertIsInstance(u.removed, tuple)
        self.assertIsInstance(u.stuck, set)
        self.assertEqual(u.removed, (3, 5))
        self.assertTrue(j.open)
        self.assertIs(j.state, N)
        self.assertEqual(j.changes(), ([], [3, 5]))
        N.restore(u)
        self.assertEqual(j.changes(), ([], []))
        N.rollback(j)
        self.assertFalse(j.open)
        with self.assertRaises(ValueError):
            N.commit(j)
        with self.assertRaises(ValueError):
            j.changes()

    def test_depth_zero_undo_survives(self):
        """A removal made with no journal open can be restored after unrelated journals."""
        P = ValueSet(6, [7, 56, 63], [3, 24])
        N = self.mod.ValueSet(6, [7, 56, 63], [3, 24])
        up, un = P.remove([3]), N.remove([3])
        jp, jn = P.journal(), N.journal()
        P.add(5), N.add(5)
        P.rollback(jp), N.rollback(jn)
        P.restore(up), N.restore(un)
        compare_states(P, N, 'restore after journal')
        with self.assertRaises(ValueError):
            N.restore(un)


class RandomDifferentialTest(unittest.TestCase):
    def test_random_targets_w1(self):
        mod = need(1)
        count = 2000 * FUZZ
        for i in range(count):
            run_random(self, mod, BASE_SEED * 1000003 + i)

    def test_random_targets_w2_w4(self):
        for width in (2, 4):
            mod = need(width)
            for i in range(300 * FUZZ):
                run_random(self, mod, BASE_SEED * 1000003 + 500000 + width * 10000 + i)

    def test_wide_inputs(self):
        """n > 64 on the 128-bit module, n > 128 on the 256-bit one."""
        for width, lo, hi in ((2, 65, 128), (4, 129, 256)):
            mod = need(width)
            for i in range(25 * FUZZ):
                rnd = random.Random(BASE_SEED * 7919 + width * 1000 + i)
                n = rnd.randint(lo, hi)
                # few rows of moderate weight so U stays small
                rows = []
                for _ in range(rnd.randint(2, 6)):
                    bits = rnd.sample(range(n), rnd.randint(2, 6))
                    rows.append(sum(1 << b for b in bits))
                pool = list(rows) + [1 << b for b in range(n)]
                values = []
                for _ in range(rnd.randint(0, 12)):
                    values.append(rnd.choice(pool) ^ rnd.choice(pool))
                cap = rnd.choice((None, 2, 3, 4))
                pair = Pair(mod, n, rows, values, cap, rnd.random() < 0.5, rnd)
                try:
                    pair.run(rnd.randint(10, 40))
                except Mismatch as e:
                    self.fail('wide n=%d case %d (ops %s): %s' % (n, i, pair.log[-8:], e))


def start_values(target, k=3):
    """Up to ``k`` value lists of real circuits for ``target``: its seeds, else constructor
    roots (aes-mixcolumns has no seed in search/linear/seeds/)."""
    out = [s.load(target.n_inputs).masks() for s in fixtures.seeds(target)[:k]]
    if not out:
        from xorflux9.moves.construct import build_root
        for name in ('paar', 'naive', 'bp')[:k]:
            out.append(build_root(name, target, random.Random(1))[0])
    return out


REAL = (('aes-mixcolumns', (None, 3, 4, 6)), ('joltik', (None, 3, 4)),
        ('fox-mu4', (None, 4, 5)), ('aes-invmixcolumns', (None, 4, 6, 19)))


class RealMapTest(unittest.TestCase):
    def test_real_maps(self):
        mod = need(1)
        for name, caps in REAL:
            try:
                target = load_target(name)
            except (OSError, ValueError, KeyError) as e:
                self.skipTest('%s: %s' % (name, e))
            for si, values in enumerate(start_values(target)):
                seed = si
                for ci, cap in enumerate(caps):
                    for rep in range(FUZZ):
                        rs = BASE_SEED * 31337 + zlib.crc32(('%s/%d/%d/%d' % (name, si, ci, rep)).encode())
                        rnd = random.Random(rs)
                        pair = Pair(mod, target.n_inputs, target.rows, values, cap,
                                    rnd.random() < 0.6, rnd, full_every=5)
                        pair.P.trim(), pair.N.trim()
                        pair.check('trim', force_full=True)
                        try:
                            pair.run(60)
                        except Mismatch as e:
                            self.fail('%s seed %s cap %s rep %d (ops %s): %s'
                                      % (name, seed, cap, rep, pair.log[-8:], e))


class ExampleMoveTest(unittest.TestCase):
    """The scaffold's example move against its Python twin (moves_example.cpp)."""

    @staticmethod
    def python_twin(st, rng, budget, memory, limit=16):
        work0 = budget.used
        helpers = sorted(set(st.values()) - st.tset)
        trace = {'components': ['drop'], 'size_before': st.count()}
        if not helpers:
            trace['reason'] = 'no_helpers'
            return None, trace, budget.used - work0
        v = rng.choice(helpers)
        budget.tick()
        trace['victim'] = v
        j = st.journal()
        u = st.remove((v,))
        if not st.tset.isdisjoint(u.stuck):
            st.rollback(j)
            trace['reason'] = 'needed'
            return None, trace, budget.used - work0
        st.trim()
        memory['drops'] = memory.get('drops', 0) + 1
        added, removed = j.changes()
        trace['components'] += ['trim']
        trace.update(removed=removed[:limit], added=added[:limit], size_after=st.count())
        return j, trace, budget.used - work0

    def test_example_move(self):
        mod = need(1)
        self.assertIn('native.example_drop', mod.move_names())
        self.assertTrue(mod.has_move('native.example_drop'))
        self.assertFalse(mod.has_move('walk.nothing'))
        target = load_target('aes-mixcolumns')
        values = start_values(target, 1)[0]
        P = ValueSet(target.n_inputs, target.rows, values, cap=None)
        N = mod.ValueSet(target.n_inputs, target.rows, values, cap=None)
        P.trim(), N.trim()
        handle = mod.configure('native.example_drop', {'settings': {}, 'objective': {},
                                                       'target': {}})
        memory = {}
        rnd = random.Random(4)
        for step in range(60):
            seed = rnd.getrandbits(63)
            use_seed = step % 2 == 0
            r1 = random.Random(seed)
            r2 = random.Random(seed)
            b1, b2 = Budget(100, None, None, 8), Budget(100, None, None, 8)
            jp, tp, wp = self.python_twin(P, r1, b1, memory)
            out = N.propose(handle, seed if use_seed else r2, b2, 'plateau', [1, 2])
            jn, tn, wn, det = out
            self.assertEqual(tp, tn)
            self.assertEqual(wp, wn)
            self.assertTrue(det)
            self.assertEqual(b1.used, b2.used)
            if not use_seed:
                self.assertEqual(r1.getstate(), r2.getstate())
            self.assertEqual(jp is None, jn is None)
            if jp is not None:
                self.assertEqual(jp.changes(), jn.changes())
                if rnd.random() < 0.6:
                    P.commit(jp), N.commit(jn)
                else:
                    P.rollback(jp), N.rollback(jn)
            compare_states(P, N, 'example step %d' % step)
            self.assertEqual(handle.memory(), dict(memory))
        handle2 = mod.configure('native.example_drop', {})
        handle2.load_memory(handle.memory())
        self.assertEqual(handle2.memory(), handle.memory())

    def test_unknown_move(self):
        mod = need(1)
        with self.assertRaises(KeyError):
            mod.configure('no.such.move', {})


class LoaderTest(unittest.TestCase):
    def test_widths(self):
        self.assertEqual(native_state.width_for(64), 1)
        self.assertEqual(native_state.width_for(65), 2)
        self.assertEqual(native_state.width_for(129), 4)
        self.assertIsNone(native_state.width_for(257))
        mod, why = native_state.load(300)
        self.assertIsNone(mod)
        self.assertIn('256', why)

    def test_python_state_roundtrip(self):
        mod = need(1)
        N = mod.ValueSet(6, [7, 56, 63], [3, 24, 5], cap=3)
        N.restrict_level1({3, 24, 5, 6})
        P = native_state.python_state(N)
        self.assertIsInstance(P, ValueSet)
        self.assertEqual(P.values(), N.values())
        self.assertEqual(P.l1allow, N.l1allow)
        self.assertEqual(P.cap, 3)
        self.assertIs(native_state.python_state(P), P)


if __name__ == '__main__':
    unittest.main()
