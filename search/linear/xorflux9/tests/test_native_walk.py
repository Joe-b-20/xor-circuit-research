"""Contract E2 for the native walk moves (``native/moves_walk.cpp``): ``walk.remove1`` and
``walk.expand`` against their Python twins in ``moves/walk.py``.

Differential (``WalkDifferentialTest``): a Python ``ValueSet`` and a native one with the same
values, cap, pair-sum setting and level-1 restriction; one Python move instance and one native
body (``configure``) per move with the same knobs.  Every proposal runs on both sides from the
same RNG (a 63-bit seed as on the engine path, or a ``random.Random`` whose full state is copied
in and out as with ``engine.replay_seeds = false``) and the same ``Budget`` (work limit,
``check_every``, sometimes a wall-clock deadline that is far away or already past, sometimes a
``stop`` callable).  Compared after every proposal: None vs Proposal, journal None vs set, the
trace (``repr``, so key order and bool/int types count), work, ``deterministic``, the budget
(used, next check, expired), the RNG state, ``journal.changes()``, the state (values, count,
depth; levels/witnesses/children/triples every few steps) and the move memory
(``move.state()`` against ``handle.memory()``).  Then both sides commit or roll back alike, so
states drift along real walk trajectories and ``RemoveOne``'s dead-victim memory evolves; now
and then the memory is moved across (Python -> JSON -> native and back, as a checkpoint resumed
on the other backend does).  Knobs vary per state: every ``rank`` rule, ``top_k``,
``local_peel``, ``skip_dead``, every expand knob, small work limits that cut proposals short.

States: random small targets (n 4..12, unit/zero/repeated rows, caps None/2..6, pair sums on and
off, level-1 restriction on and off, sometimes untrimmed or infeasible starts) and real maps:
aes-mixcolumns caps 3/4/5/None, aes-invmixcolumns 5/6, joltik, fox-mu4, fox-mu8, aes-sbox-bottom,
whirlpool-maelstrom (64 inputs, the w1 module at its edge) and aria (128 inputs, w2), from seeds
when they fit the cap, else from constructor roots built at the cap.

``XF9_FUZZ=N`` multiplies the number of states (long runs); ``XF9_FUZZ_SEED`` changes the base
seed; ``XF9_WALK_REAL=0`` skips the big maps (fox-mu8, whirlpool, aria).

``NativeBackendLocalMoves``: the walk-move unit tests of ``test_moves_local_controls`` and
``test_moves_local_random`` run again with native states (moves through ``propose_on``: walk
moves natively, LNS/depth through the bridge).

Skipped when the native module cannot be built or loaded.
"""
import json
import os
import random
import time
import unittest
import zlib
from functools import lru_cache
from unittest import mock

from xorflux9.config.settings import build
from xorflux9.core import native_state
from xorflux9.core.budget import Budget
from xorflux9.core.objective import Objective
from xorflux9.core.target import load_target, random_target
from xorflux9.core.valueset import ValueSet
from xorflux9.moves import walk
from xorflux9.moves.base import MoveContext
from xorflux9.tests import fixtures

FUZZ = int(os.environ.get('XF9_FUZZ', '1') or 1)
BASE_SEED = int(os.environ.get('XF9_FUZZ_SEED', '0') or 0)
REAL_BIG = os.environ.get('XF9_WALK_REAL', '1') != '0'

MOVES = {'walk.remove1': walk.RemoveOne, 'walk.expand': walk.Expand}


def module_for(n):
    mod, why = native_state.load(n)
    if mod is None:
        raise unittest.SkipTest('native kernel unavailable: %s' % why)
    return mod


class Mismatch(AssertionError):
    pass


COVERAGE = {}       # move -> {trace reason / feature: count} over the run (XF9_WALK_VERBOSE)


# ------------------------------------------------------------------------------ knobs
@lru_cache(maxsize=None)
def settings_for(items):
    return build(layers=[('test', dict(items))])


def random_knobs(rnd):
    """A random knob assignment for the walk sections (and the trace clip limit)."""
    k = {
        'moves.walk.repair.rank': rnd.choice(('weight_reuse', 'weight_reuse', 'weight', 'random')),
        'moves.walk.repair.top_k': rnd.choice((1, 2, 4, 16, 16)),
        'moves.walk.repair.local_peel': rnd.random() < 0.7,
        'moves.walk.remove1.skip_dead': rnd.random() < 0.75,
        'moves.walk.expand.victims': rnd.choice((1, 2, 4, 4, 7)),
        'moves.walk.expand.first_candidates': rnd.choice((1, 3, 8, 8)),
        'moves.walk.expand.head_fraction': rnd.choice((0.0, 0.5, 0.5, 1.0, 0.3)),
        'moves.walk.expand.second_k': rnd.choice((1, 4, 8, 16)),
        'moves.walk.expand.results': rnd.choice((1, 1, 3)),
    }
    if rnd.random() < 0.2:
        k['telemetry.trace_values_max'] = rnd.choice((0, 1, 3))
    if rnd.random() < 0.35:
        k['moves.walk.remove1.tries'] = rnd.choice((2, 3, 8, 1000))
    return k


# ------------------------------------------------------------------------------ the driver
class Counter:
    """A deterministic ``stop`` callable: true from its k-th poll on."""

    def __init__(self, k):
        self.k = k
        self.calls = 0

    def __call__(self):
        self.calls += 1
        return self.calls >= self.k


class WalkPair:
    """Python state + Python moves against native state + native bodies, in lockstep."""

    def __init__(self, target, values, cap, pairsums, rnd, knobs, l1=False, trim=True,
                 objective=None, full_every=8):
        self.target = target
        self.n = target.n_inputs
        self.rnd = rnd
        self.mod = module_for(self.n)
        self.P = ValueSet(self.n, target.rows, values, cap=cap, pairsums=pairsums)
        self.N = self.mod.ValueSet(self.n, target.rows, values, cap=cap, pairsums=pairsums)
        if trim:
            self.P.trim()
            self.N.trim()
        if l1:
            have = {v for v in self.P.values() if v.bit_count() == 2}
            extra = set()
            for _ in range(rnd.randint(0, 3 * self.n)):
                a, b = rnd.sample(range(self.n), 2)
                extra.add(1 << a | 1 << b)
            allowed = have | {v for v in extra if rnd.random() < 0.6}
            self.P.restrict_level1(allowed)
            self.N.restrict_level1(allowed)
        self.settings = settings_for(tuple(sorted(knobs.items())))
        self.objective = objective or Objective('gates', depth_cap=cap)
        self.params = native_state.move_params(self.settings, self.objective, target)
        self.moves = {}
        for name, cls in MOVES.items():
            self.moves[name] = [cls(self.settings), self.mod.configure(name, self.params)]
        self.full_every = full_every
        self.steps = 0
        self.stats = {'proposals': 0, 'edited': 0, 'noop': 0}
        self.log = []

    # ---- comparison
    def compare_state(self, where, full=False):
        P, N = self.P, self.N
        a = (P.values(), P.count(), P.depth(), P.ok())
        b = (N.values(), N.count(), N.depth(), N.ok())
        if a != b:
            raise Mismatch('%s: state differs: python %r native %r' % (where, a[1:], b[1:]))
        if full:
            if (dict(P.level) != N.level_dict() or dict(P.par) != N.par_dict()
                    or {k: set(v) for k, v in P.kids.items()} != N.kids_dict()
                    or {k: set(v) for k, v in P.tri.items()} != N.tri_dict()):
                raise Mismatch('%s: levels/witnesses/children/triples differ' % where)
            try:
                N.check()
            except AssertionError as e:
                raise Mismatch('%s: native check() failed: %s' % (where, e))

    def budgets(self):
        rnd = self.rnd
        r = rnd.random()
        if r < 0.3:
            limit = rnd.choice((1, 2, 3, 5, 8, 13, 30, 60, 100, 300))
        elif r < 0.4:
            limit = None
        else:
            limit = rnd.choice((1000, 10 ** 5, 10 ** 6))
        ce = rnd.choice((1, 2, 7, 128, 128, 128))
        deadline = None
        stop_k = None
        r = rnd.random()
        if r < 0.05:
            deadline = time.monotonic() - 1.0      # already past: expires at the first poll
        elif r < 0.1:
            deadline = time.monotonic() + 3600.0   # far away: never seen
        elif r < 0.14:
            stop_k = rnd.randint(1, 6)
        make = lambda: Budget(limit, deadline, Counter(stop_k) if stop_k else None, ce)  # noqa: E731
        b1, b2 = make(), make()
        if rnd.random() < 0.1:
            # a budget that already spent some work (the engine never does this; the move
            # must count work relative to budget.used)
            pre = rnd.randint(0, 5)
            b1.used = b2.used = pre
        return b1, b2

    def propose(self, name):
        rnd = self.rnd
        move, handle = self.moves[name]
        self.steps += 1
        where = '%s step %d' % (name, self.steps)
        seed = rnd.getrandbits(63)
        mode = rnd.random()
        r1 = random.Random(seed)
        if mode < 0.25:
            # full RNG state (engine.replay_seeds = false): a used generator is copied in/out
            for _ in range(rnd.randint(0, 3)):
                r1.random()
            r2 = random.Random()
            r2.setstate(r1.getstate())
            arg = r2
        else:
            r2 = None
            arg = seed
        b1, b2 = self.budgets()
        ctx = MoveContext(state=self.P, target=self.target, objective=self.objective,
                          best_key=(), rng=r1, cfg=move.cfg, budget=b1, settings=self.settings)
        key0 = self.P.key()
        prop = move.propose(ctx)
        out = self.N.propose(handle, arg, b2, 'plateau', [1, 2])
        self.stats['proposals'] += 1
        self.log.append((name, seed, b1.limit))
        if prop is not None:
            cov = COVERAGE.setdefault(name, {})
            for key in [prop.trace.get('reason', 'edited')] + [k for k in ('dead', 'rank', 'results')
                                                               if k in prop.trace]:
                cov[key] = cov.get(key, 0) + 1
            if prop.trace.get('rank'):
                cov['rank>0'] = cov.get('rank>0', 0) + 1
            if (prop.trace.get('results') or 0) > 1:
                cov['results>1'] = cov.get('results>1', 0) + 1
            if prop.trace.get('evaluated') is not None and prop.trace.get('evaluated', 0) < min(
                    prop.trace.get('candidates', 0), self.moves[name][0].top_k):
                cov['cut_short'] = cov.get('cut_short', 0) + 1
        if (prop is None) != (out is None):
            raise Mismatch('%s: python %r native %r' % (where, prop, out))
        if prop is None:
            self.compare_state(where)
            return
        jn, tn, wn, det = out
        if repr(prop.trace) != repr(tn):
            raise Mismatch('%s: trace differs:\n python %r\n native %r' % (where, prop.trace, tn))
        if prop.work != wn or prop.deterministic != det or det is not True:
            raise Mismatch('%s: work/deterministic python %r/%r native %r/%r'
                           % (where, prop.work, prop.deterministic, wn, det))
        if (b1.used, b1._next_check, b1._expired) != (b2.used, b2._next_check, b2._expired):
            raise Mismatch('%s: budget python %r native %r' % (
                where, (b1.used, b1._next_check, b1._expired), (b2.used, b2._next_check, b2._expired)))
        if b1.stop is not None and b1.stop.calls != b2.stop.calls:
            raise Mismatch('%s: stop polls python %d native %d' % (where, b1.stop.calls, b2.stop.calls))
        if r2 is not None and r1.getstate() != r2.getstate():
            raise Mismatch('%s: RNG state differs after the proposal' % where)
        if (prop.journal is None) != (jn is None):
            raise Mismatch('%s: journal python %r native %r' % (where, prop.journal, jn))
        mp, mn = move.state(), handle.memory()
        if repr(mp) != repr(mn):
            raise Mismatch('%s: memory python %r native %r' % (where, mp, mn))
        full = self.steps % self.full_every == 0
        if prop.journal is None:
            self.stats['noop'] += 1
            if self.P.key() != key0:
                raise Mismatch('%s: journal-free proposal changed the state' % where)
            self.compare_state(where, full)
            return
        self.stats['edited'] += 1
        if prop.journal.changes() != jn.changes():
            raise Mismatch('%s: journal changes python %r native %r'
                           % (where, prop.journal.changes(), jn.changes()))
        self.compare_state(where + ' (proposed)', full)
        if rnd.random() < 0.5:
            self.P.commit(prop.journal)
            self.N.commit(jn)
        else:
            self.P.rollback(prop.journal)
            self.N.rollback(jn)
            if self.P.key() != key0:
                raise Mismatch('%s: rollback not exact' % where)
        self.compare_state(where + ' (closed)', full)

    def swap_memory(self):
        """Checkpoint/resume across backends: each side loads the other's memory via JSON."""
        for name in MOVES:
            move, handle = self.moves[name]
            dp = json.loads(json.dumps(move.state()))
            dn = json.loads(json.dumps(handle.memory()))
            fresh = MOVES[name](self.settings)
            fresh.load_state(dn)
            h2 = self.mod.configure(name, self.params)
            h2.load_memory(dp)
            if repr(fresh.state()) != repr(move.state()) or repr(h2.memory()) != repr(handle.memory()):
                raise Mismatch('memory round trip of %s: %r / %r' % (name, fresh.state(), h2.memory()))
            self.moves[name] = [fresh, h2]

    def run(self, proposals, expand_share=0.3):
        for _ in range(proposals):
            name = 'walk.expand' if self.rnd.random() < expand_share else 'walk.remove1'
            self.propose(name)
            if self.rnd.random() < 0.02:
                self.swap_memory()
        self.compare_state('final', True)


def random_rows(rnd, n):
    m = rnd.randint(1, n + 2)
    rows = []
    for _ in range(m):
        k = rnd.random()
        if k < 0.06:
            rows.append(0)
        elif k < 0.14:
            rows.append(1 << rnd.randrange(n))
        elif k < 0.2 and rows:
            rows.append(rnd.choice(rows))
        else:
            rows.append(rnd.getrandbits(n))
    return rows


def naive_values(n, rows, rnd):
    out = set()
    for row in rows:
        bits = [1 << i for i in range(n) if row >> i & 1]
        rnd.shuffle(bits)
        acc = 0
        for b in bits:
            acc ^= b
            if acc.bit_count() > 1:
                out.add(acc)
    return out


@lru_cache(maxsize=None)
def real_start(name, cap, which):
    """Start values for a real map: a seed that fits the cap, else a constructor root at it."""
    from xorflux9.moves.construct import build_root
    target = load_target(name)
    fits = [s for s in fixtures.seeds(target) if cap is None or (s.depth or 99) <= cap]
    if which < len(fits):
        return target, tuple(fits[which].load(target.n_inputs).masks())
    ctor = ('paar', 'naive')[(which - len(fits)) % 2]
    values, _ = build_root(ctor, target, random.Random(which), cap=cap)
    return target, tuple(values)


def describe(pair, seed):
    return 'seed %d (n=%d cap=%s, last proposals %s)' % (seed, pair.n, pair.P.cap, pair.log[-4:])


class WalkDifferentialTest(unittest.TestCase):
    """Proposal-level E2 differential test (see the module docstring)."""

    def setUp(self):
        module_for(8)
        self.totals = {'proposals': 0, 'edited': 0, 'noop': 0}

    def tearDown(self):
        if os.environ.get('XF9_WALK_VERBOSE'):
            print('\n%s: %r %r' % (self.id(), self.totals, COVERAGE))

    def run_pair(self, pair, seed, proposals, expand_share=0.3):
        try:
            pair.run(proposals, expand_share)
        except (Mismatch, RuntimeError, ValueError, KeyError) as e:
            self.fail('%s: %s' % (describe(pair, seed), e))
        for k in self.totals:
            self.totals[k] += pair.stats[k]

    def test_random_targets(self):
        for i in range(90 * FUZZ):
            seed = BASE_SEED * 1000003 + i
            rnd = random.Random(seed)
            n = rnd.randint(4, 12)
            rows = random_rows(rnd, n)
            values = set(naive_values(n, rows, rnd))
            for _ in range(rnd.randint(0, 2 * n)):
                values.add(rnd.getrandbits(n))
            cap = rnd.choice((None, None, 2, 3, 4, 5, 6))
            target = random_target(n, 1, seed=1)
            target = type(target).make('rand%d' % i, n, rows)
            pair = WalkPair(target, sorted(values), cap, rnd.random() < 0.7, rnd,
                            random_knobs(rnd), l1=rnd.random() < 0.2,
                            trim=rnd.random() < 0.9)
            self.run_pair(pair, seed, rnd.randint(100, 260))

    def test_tiny_budgets(self):
        """Work limits of 1..40 units on every proposal: cut-short proposals everywhere."""
        for i in range(25 * FUZZ):
            seed = BASE_SEED * 7919 + 77 + i
            rnd = random.Random(seed)
            n = rnd.randint(5, 10)
            rows = random_rows(rnd, n)
            target = random_target(n, 1, seed=1)
            target = type(target).make('tiny%d' % i, n, rows)
            pair = WalkPair(target, sorted(naive_values(n, rows, rnd)),
                            rnd.choice((None, 3, 4)), True, rnd, random_knobs(rnd))
            budgets = pair.budgets

            def small(pair=pair, rnd=rnd):
                lim = rnd.randint(1, 40)
                return Budget(lim, None, None, 128), Budget(lim, None, None, 128)
            pair.budgets = small
            self.run_pair(pair, seed, 120, expand_share=0.5)
            pair.budgets = budgets

    def real_case(self, name, caps, proposals, starts=2, expand_share=0.25):
        for cap in caps:
            for which in range(starts):
                for rep in range(FUZZ):
                    seed = BASE_SEED * 31337 + zlib.crc32(('%s/%s/%d/%d' % (name, cap, which, rep)).encode())
                    rnd = random.Random(seed)
                    try:
                        target, values = real_start(name, cap, which)
                    except (OSError, KeyError) as e:
                        self.skipTest('%s: %s' % (name, e))
                    pair = WalkPair(target, values, cap, rnd.random() < 0.8, rnd,
                                    random_knobs(rnd), l1=rnd.random() < 0.15,
                                    full_every=25)
                    self.run_pair(pair, seed, proposals, expand_share)

    def test_aes_mixcolumns(self):
        self.real_case('aes-mixcolumns', (3, 4, 5, None), 150)

    def test_aes_invmixcolumns(self):
        self.real_case('aes-invmixcolumns', (5, 6), 100)

    def test_small_real_maps(self):
        self.real_case('joltik', (4, 5, None), 150)
        self.real_case('fox-mu4', (5, None), 70, starts=1)
        self.real_case('aes-sbox-bottom', (4, None), 150)

    @unittest.skipUnless(REAL_BIG, 'XF9_WALK_REAL=0')
    def test_big_maps(self):
        """fox-mu8 (64 inputs, ~600 values), whirlpool-maelstrom (64), aria (128: w2)."""
        self.real_case('fox-mu8', (10,), 25, starts=1, expand_share=0.15)
        self.real_case('whirlpool-maelstrom', (6,), 25, starts=1, expand_share=0.15)
        self.real_case('aria', (4,), 25, starts=1, expand_share=0.15)

    def test_wide_random(self):
        """n > 64 (w2) and n > 128 (w4) random sparse targets."""
        for width, lo, hi in ((2, 65, 128), (4, 129, 256)):
            for i in range(4 * FUZZ):
                seed = BASE_SEED * 7919 + width * 1000 + i
                rnd = random.Random(seed)
                n = rnd.randint(lo, hi)
                rows = []
                for _ in range(rnd.randint(3, 8)):
                    bits = rnd.sample(range(n), rnd.randint(2, 7))
                    rows.append(sum(1 << b for b in bits))
                target = random_target(8, 1, seed=1)
                target = type(target).make('wide%d' % i, n, rows)
                values = naive_values(n, rows, rnd)
                pair = WalkPair(target, sorted(values), rnd.choice((None, 3, 4)), rnd.random() < 0.7,
                                rnd, random_knobs(rnd))
                self.run_pair(pair, seed, 80, expand_share=0.4)


class KeyHashTest(unittest.TestCase):
    """RemoveOne's ``dead_on`` is CPython's hash(frozenset) of the state key: the native body
    must produce the same number (checkpoints carry it across backends)."""

    def test_dead_on_matches_python_hash(self):
        mod = module_for(12)
        # A state where every victim is dead (no repair): remove1 records dead_on at once.
        rnd = random.Random(5)
        hits = 0
        for i in range(300):
            n = rnd.randint(4, 12)
            rows = random_rows(rnd, n)
            target = random_target(n, 1, seed=1)
            target = type(target).make('h%d' % i, n, rows)
            values = sorted(naive_values(n, rows, rnd) | {rnd.getrandbits(n) for _ in range(n)})
            N = mod.ValueSet(n, rows, values, cap=rnd.choice((None, 2, 3)), pairsums=True)
            N.trim()
            s = settings_for(tuple(sorted({'moves.walk.repair.top_k': 64}.items())))
            h = mod.configure('walk.remove1', native_state.move_params(s, Objective(), target))
            for k in range(8):
                N.propose(h, rnd.getrandbits(63), Budget(10 ** 6), 'plateau', [])
                m = h.memory()
                if m:
                    hits += 1
                    self.assertEqual(m['dead_on'], hash(N.key()))
                    break
        self.assertGreater(hits, 20)


class TriesTest(unittest.TestCase):
    """``moves.walk.remove1.tries``: both backends agree (also covered by random_knobs), and
    the positive control: on states with many no-repair victims, tries > 1 turns no-op
    proposals into edits while every edit is still one of the tries=1 edits."""

    def test_tries_positive_control(self):
        rnd = random.Random(11)
        noop1 = noop4 = edits4 = 0
        for i in range(30):
            n = rnd.randint(5, 10)
            rows = random_rows(rnd, n)
            target = random_target(n, 1, seed=1)
            target = type(target).make('t%d' % i, n, rows)
            values = sorted(naive_values(n, rows, rnd) | {rnd.getrandbits(n) for _ in range(n)})
            cap = rnd.choice((None, 3))
            P = ValueSet(n, rows, values, cap=cap, pairsums=True)
            P.trim()
            key0 = P.key()
            outcomes = {}
            for tries in (1, 4):
                s = settings_for(tuple(sorted({'moves.walk.remove1.tries': tries,
                                               'moves.walk.remove1.skip_dead': False}.items())))
                mv = walk.RemoveOne(s)
                for k in range(6):
                    ctx = MoveContext(state=P, target=target,
                                      objective=Objective('gates', depth_cap=cap), best_key=(),
                                      rng=random.Random(1000 * i + k), cfg=mv.cfg,
                                      budget=Budget(10 ** 6), settings=s)
                    prop = mv.propose(ctx)
                    if prop.journal is None:
                        if tries == 1:
                            noop1 += 1
                        else:
                            noop4 += 1
                        continue
                    outcomes.setdefault(tries, set()).add(frozenset(P.key()))
                    if tries == 4:
                        edits4 += 1
                        self.assertLessEqual(len(prop.trace['victims']), 4)
                        self.assertEqual(prop.trace['tries'], len(prop.trace['victims']))
                    P.rollback(prop.journal)
                    self.assertEqual(P.key(), key0)
            # every tries=4 edit is reachable with one victim: a single-victim proposal of it
            one = set()
            s1 = settings_for(tuple(sorted({'moves.walk.remove1.skip_dead': False}.items())))
            mv1 = walk.RemoveOne(s1)
            for k in range(100):
                ctx = MoveContext(state=P, target=target,
                                  objective=Objective('gates', depth_cap=cap), best_key=(),
                                  rng=random.Random(k), cfg=mv1.cfg, budget=Budget(10 ** 6),
                                  settings=s1)
                prop = mv1.propose(ctx)
                if prop.journal is not None:
                    one.add(frozenset(P.key()))
                    P.rollback(prop.journal)
            for key in outcomes.get(4, ()):
                self.assertIn(key, one)
        self.assertGreater(noop1, 20)
        self.assertGreater(noop1 - noop4, 8)
        self.assertGreater(edits4, 0)


# ------------------------------------------------------------------------------ engine (E3)
E3_STEPS = int(os.environ.get('XF9_WALK_E3_STEPS', '0') or 0)


def make_engine(backend, target, objective, assignments, seed, rng_seed, walk_only):
    from xorflux9.engine import Engine
    from xorflux9.moves.base import load_all
    from xorflux9.tests.test_native_engine import REPLAYABLE, Recorder
    settings = build(assignments=(*REPLAYABLE, *assignments, 'engine.backend=%s' % backend))
    registry = load_all()
    names = sorted(MOVES) if walk_only else sorted(registry)
    moves = [registry[name](settings) for name in names]
    rec = Recorder(settings)
    engine = Engine(target, objective, settings, rng_seed=rng_seed, recorder=rec, worker_id='w0',
                    seed_circuit=seed, moves=moves)
    engine.on_record(lambda record: {'equivalent': True, 'gate_count': record['gate_count'],
                                     'depth': record['depth']})
    return engine, rec, settings


class WalkEngineTest(unittest.TestCase):
    """Contract E3 with native walk bodies: python vs native backend, walk-only engines and the
    full default move set (other moves bridged), identical StepResult streams and state keys,
    a checkpoint -> JSON -> resume on the *other* backend mid-run, forced restarts.
    ``XF9_WALK_E3_STEPS`` overrides the steps per case."""

    @classmethod
    def setUpClass(cls):
        module_for(64)

    def run_pair(self, label, target, objective, assignments=(), seed=None, steps=1000,
                 rng_seed=7, walk_only=True, resume_at=None):
        from xorflux9.engine import Engine
        from xorflux9.tests.test_native_engine import Recorder, clean_checkpoint
        steps = E3_STEPS or steps
        a, ra, _ = make_engine('python', target, objective, assignments, seed, rng_seed, walk_only)
        b, rb, _ = make_engine('native', target, objective, assignments, seed, rng_seed, walk_only)
        self.assertTrue(native_state.is_native(b.state), label)
        self.assertEqual(a.state.key(), b.state.key(), label + ': initial state')
        names = [m.name for m in a._moves]
        resumed = False
        for i in range(steps):
            sa = a.step()
            sb = b.step()
            if sa != sb or a.state.key() != b.state.key():
                self.fail('%s: step %d differs:\n python %r\n native %r' % (label, i + 1, sa, sb))
            if resume_at is not None and i + 1 == resume_at:
                da = json.loads(json.dumps(a.checkpoint()))
                db = json.loads(json.dumps(b.checkpoint()))
                self.assertEqual(db.pop('backend', None), 'native')
                self.assertEqual(clean_checkpoint(da), clean_checkpoint(db), label + ': checkpoint')
                registry = {m.name: type(m) for m in a._moves}
                # the native engine continues from the Python checkpoint and vice versa
                b = Engine.resume(da, target, objective, b.settings, recorder=Recorder(b.settings),
                                  moves=[registry[n](b.settings) for n in names])
                a = Engine.resume(db, target, objective, a.settings, recorder=Recorder(a.settings),
                                  moves=[registry[n](a.settings) for n in names])
                self.assertTrue(native_state.is_native(b.state))
                self.assertFalse(native_state.is_native(a.state))
                resumed = True
        self.assertEqual(a.rng.getstate(), b.rng.getstate(), label + ': engine rng')
        self.assertEqual(clean_checkpoint(a.checkpoint()), clean_checkpoint(b.checkpoint()),
                         label + ': final checkpoint')
        if not resumed:
            self.assertEqual(ra.kept, rb.kept, label + ': events')
        # the walk moves really ran natively on the native engine
        for m in b._moves:
            if m.name in MOVES:
                self.assertIsNotNone(getattr(m, '_xf_native_body', None), label + ' ' + m.name)
        return a, b

    def test_joltik_walk_only(self):
        target = load_target('joltik')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)       # 44@7 > cap 5: repaired
        obj = Objective('gates', depth_cap=5, soft_depth_slack=1)
        a, b = self.run_pair('joltik cap 5 walk', target, obj, ('restart.stall_proposals=150',),
                             seed=seed, steps=3000, resume_at=1400)
        self.assertGreater(b.counters['restarts'], 0)

    def test_mixcolumns_walk_only(self):
        target = load_target('aes-mixcolumns')
        obj = Objective('gates', depth_cap=4, soft_depth_slack=1)
        self.run_pair('mixcolumns cap 4 walk', target, obj,
                      ('construct.mix.anneal3=0.0', 'restart.stall_proposals=300'),
                      steps=1500, rng_seed=2, resume_at=700)

    def test_random_full_move_set(self):
        target = random_target(10, 10, seed=12)
        obj = Objective('gates', depth_cap=4, soft_depth_slack=1)
        self.run_pair('random 10x10 cap 4 full', target, obj,
                      ('restart.stall_proposals=100',), steps=800, rng_seed=5, walk_only=False,
                      resume_at=350)

    def test_joltik_without_replay_seeds(self):
        """engine.replay_seeds = false: native bodies use the engine RNG's full state."""
        target = load_target('joltik')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective('gates', depth_cap=5, soft_depth_slack=1)
        self.run_pair('joltik cap 5 no replay seeds', target, obj,
                      ('engine.replay_seeds=false', 'restart.stall_proposals=300',
                       'construct.mix.anneal3=0.0'),
                      seed=seed, steps=1500, rng_seed=11, resume_at=600)

    def test_invmixcolumns_cap5(self):
        target, values = real_start('aes-invmixcolumns', 5, 0)      # a constructor root at cap 5
        obj = Objective('gates', depth_cap=5, soft_depth_slack=1)
        self.run_pair('invmixcolumns cap 5 walk', target, obj, ('restart.stall_proposals=400',),
                      seed=list(values), steps=1200, rng_seed=4, resume_at=500)

    def test_fox_mu8_walk_only(self):
        target = load_target('fox-mu8')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)             # 540@14, uncapped
        obj = Objective('gates', depth_cap=None)
        self.run_pair('fox-mu8 uncapped walk', target, obj, ('restart.stall_proposals=400',),
                      seed=seed, steps=500, rng_seed=6, resume_at=200)

    def test_fox_mu4_full_move_set(self):
        target = load_target('fox-mu4')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective('gates', depth_cap=None)
        self.run_pair('fox-mu4 uncapped full', target, obj, ('restart.stall_proposals=200',),
                      seed=seed, steps=400, rng_seed=3, walk_only=False)


# ------------------------------------------------------------------------------ local-move tests
def _native_valueset(n, rows, values=(), cap=None, pairsums=False):
    return module_for(n).ValueSet(n, rows, values, cap=cap, pairsums=pairsums)


def _routed(orig):
    def propose(self, ctx):
        if native_state.is_native(ctx.state):
            return native_state.propose_on(self, ctx)
        return orig(self, ctx)
    propose._xf_routed = True
    return propose


class _NativeBackend:
    """Mixin: run an existing local-move TestCase with native states (ValueSet replaced by the
    native kernel; every move routed through ``propose_on``)."""

    @classmethod
    def setUpClass(cls):
        module_for(8)
        from xorflux9.tests import (test_moves_local_controls as C, test_moves_local_random as R,
                                    test_moves_local_util as U)
        cls._patches = [mock.patch.object(U, 'ValueSet', _native_valueset),
                        mock.patch.object(R, 'ValueSet', _native_valueset),
                        mock.patch.object(C, 'ValueSet', _native_valueset)]
        for cls_ in U.MOVES.values():
            cls._patches.append(mock.patch.object(cls_, 'propose', _routed(cls_.propose)))
        for p in cls._patches:
            p.start()
        super().setUpClass()

    @classmethod
    def tearDownClass(cls):
        super().tearDownClass()
        for p in reversed(cls._patches):
            p.stop()


def _local_cases():
    from xorflux9.tests import test_moves_local_controls as C, test_moves_local_random as R
    out = {}
    for base in (C.ToyControls, C.ExpandControl, R.RandomChains, R.EdgeTargets, R.RealSeeds):
        out['Native' + base.__name__] = type('Native' + base.__name__, (_NativeBackend, base), {})
    return out


globals().update(_local_cases())


if __name__ == '__main__':
    unittest.main()
