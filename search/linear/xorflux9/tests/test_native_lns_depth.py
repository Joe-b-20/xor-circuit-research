"""Contract E2/E3 for the native LNS and depth-repair bodies (native/moves_lns.cpp,
native/moves_depth.cpp, native/rebuild.cpp) against moves/lns.py, moves/depth.py and
moves/rebuild.py.

* Function level: ``reconstruct`` and ``greedy`` on many banks (states enlarged with random
  values as the moves do), through the test hooks ``native.rebuild.reconstruct`` /
  ``native.rebuild.greedy``: chosen set, full stats, work, budget and RNG state after the call,
  over random caps (None, the state's cap, tighter ones), preferred costs (None, integer and
  fractional), incumbents (witness, recipes_within of a greedy result), beam knobs and budgets.
* Proposal level: chains of ``lns.rebuild`` and ``depth.repair`` proposals on a Python
  ``ValueSet`` and a native state from the same state, seed, budget, memory and context: None vs
  Proposal, journal None vs set, ordered trace (keys, values, key order, types), work, budget,
  RNG state, journal changes, state after a random commit/rollback, move memory after every
  step and a cross-backend memory swap through JSON every few steps.  Random knobs (every knob
  that changes control flow), tiny budgets, phases, objectives (gates / depth_then_gates, real
  caps below the search cap, soft slack), level-1 restriction, pair-sum index on/off, random
  maps (n 4..12) and real maps at the 64-, 128- and 256-bit widths.
* ``repair_to`` directly (the engine's seed repair) through ``native_repair_to``.
* E3: engines with the native LNS/depth bodies (other moves bridged) against the Python engine
  (``scheduler.cost=work``, ``budget.mode=work``): identical StepResult streams, state keys,
  RNG and checkpoints, checkpoint -> JSON -> resume on the other backend, forced restarts, a
  seed deeper than the cap (native seed repair) and the repair phase.
* The existing move tests (tests/test_moves_local_controls.py, tests/test_moves_local_random.py)
  re-run with native states (``propose`` routed through ``propose_on``).

``XF9_FUZZ=N`` multiplies the volumes (long runs), ``XF9_FUZZ_SEED`` changes the base seed,
``XF9_E3_STEPS`` sets the engine steps per E3 case (default 300).
"""
import json
import os
import random
import time
import unittest
import zlib
from unittest import mock

from xorflux9.config.settings import build, for_sections
from xorflux9.core import native_state
from xorflux9.core.budget import Budget
from xorflux9.core.objective import Objective
from xorflux9.core.target import Target, load_target, random_target
from xorflux9.core.valueset import ValueSet
from xorflux9.moves import depth, lns, rebuild
from xorflux9.moves.base import MoveContext
from xorflux9.tests import fixtures

FUZZ = int(os.environ.get('XF9_FUZZ', '1') or 1)
BASE_SEED = int(os.environ.get('XF9_FUZZ_SEED', '0') or 0)
E3_STEPS = int(os.environ.get('XF9_E3_STEPS', '300') or 300)
PHASES = ('burst', 'plateau', 'repair')


def module_for(n):
    mod, why = native_state.load(n)
    if mod is None:
        raise unittest.SkipTest('native kernel unavailable: %s' % why)
    return mod


def rseed(*parts):
    return BASE_SEED * 1000003 + zlib.crc32('/'.join(str(p) for p in parts).encode())


def canon(o):
    """Order- and type-exact form of a trace / memory (dict key order, bool vs int, floats)."""
    if isinstance(o, dict):
        return ('d', [(k, canon(v)) for k, v in o.items()])
    if isinstance(o, (list, tuple)):
        return ('l', [canon(v) for v in o])
    if isinstance(o, bool):
        return ('b', o)
    if isinstance(o, float):
        return ('f', o.hex())
    if o is None or isinstance(o, (int, str)):
        return o
    raise TypeError('unexpected %r in a trace' % (o,))


# ------------------------------------------------------------------------------ settings
LNS = 'moves.lns.rebuild.'
RB = 'moves.rebuild.'
DR = 'moves.depth.repair.'


def rebuild_knobs(r):
    o = {}
    if r.random() < 0.6:
        o[RB + 'noise'] = r.choice([0.0, 0.0625, 0.5, 1.0])
    if r.random() < 0.6:
        o[RB + 'beam_width'] = r.choice([1, 2, 6, 9])
    if r.random() < 0.6:
        o[RB + 'lookahead'] = r.choice([0.0, 0.45, 1.3])
    if r.random() < 0.5:
        o[RB + 'complete_head'] = r.choice([0, 1, 4])
    if r.random() < 0.5:
        o[RB + 'complete_every'] = r.choice([1, 2, 6])
    return o


def lns_knobs(r):
    o = rebuild_knobs(r)
    if r.random() < 0.7:
        o[LNS + 'op_small'], o[LNS + 'op_cone'], o[LNS + 'op_big'] = (
            r.choice([0.0, 0.1, 0.35, 0.45, 1.0, 2.5]) for _ in range(3))
    if r.random() < 0.4:
        o[LNS + 'small_p'] = [r.choice([0.0, 0.1, 0.3, 0.45, 1.0]) for _ in range(r.randint(0, 5))]
    if r.random() < 0.5:
        o[LNS + 'cone_min'] = r.randint(1, 3)
        o[LNS + 'cone_max'] = r.randint(1, 6)
    if r.random() < 0.5:
        o[LNS + 'big_min'] = r.randint(1, 10)
        o[LNS + 'big_max'] = r.randint(1, 20)
    for k, choices in (('inject_cone', (0, 1, 6)), ('inject_big', (0, 2, 8)),
                       ('inject_inputs', (0, 1, 2, 3)), ('draws_base', (0, 3, 12, 16)),
                       ('draws_extra', (0, 1, 12)), ('pair_inputs', (True, False)),
                       ('hot_frac', (0.0, 0.5, 1.0)), ('extra_cost', (0, 1, 2, 5)),
                       ('vic_cost', (0, 1, 3, 7)),
                       ('strategy', ('greedy', 'deadline', 'mixed', 'mixed')),
                       ('deadline_p', (0.0, 0.05, 0.3, 1.0)),
                       ('deadline_states', (0, 1, 7, 60, 400)), ('peel', ('full', 'off')),
                       ('peel_window', (0, 2, 6, 20)), ('peel_passes', (0.0, 0.37, 1.0, 2.5)),
                       ('pool_limit', (1, 7, 60, 6000)), ('hot_limit', (1, 5, 1000)),
                       ('pool_init', (0, 5, 200, 2000)), ('peel_seen_max', (1, 2, 2048))):
        if r.random() < 0.35:
            o[LNS + k] = r.choice(choices)
    return o


def depth_knobs(r):
    o = rebuild_knobs(r)
    for k, choices in (('squeeze', (True, False)), ('injections', (0, 1, 6, 12)),
                       ('shallow_pairs', (0, 3, 24, 60)), ('extra_cost', (0, 1, 2, 5)),
                       ('max_states', (0, 1, 20, 200, 800))):
        if r.random() < 0.4:
            o[DR + k] = r.choice(choices)
    return o


def make_settings(r, overrides):
    """Full settings (trace limit from telemetry.trace_values_max) or section-only settings
    (the 16-value fallback)."""
    if r.random() < 0.75:
        over = dict(overrides)
        if r.random() < 0.4:
            over['telemetry.trace_values_max'] = r.choice([1, 3, 64])
        return build(layers=[('test', over)])
    return for_sections(lns.KNOBS, rebuild.KNOBS, depth.KNOBS, overrides=overrides)


def random_budget(r, limit_small=400):
    x = r.random()
    if x < 0.2:
        limit = None
    elif x < 0.7:
        limit = 10 ** 7
    else:
        limit = r.randint(1, limit_small)
    ce = r.choice([1, 8, 128])
    pre = r.choice([0, 0, 0, 5])
    pair = []
    for _ in range(2):
        b = Budget(limit, None, None, ce)
        if pre:
            b.tick(pre)
        pair.append(b)
    return pair


# ------------------------------------------------------------------------------ starts
def naive_values(target, rng):
    out = set()
    for row in target.rows:
        bits = [1 << i for i in range(target.n_inputs) if row >> i & 1]
        rng.shuffle(bits)
        acc = 0
        for b in bits:
            acc ^= b
            if acc.bit_count() > 1:
                out.add(acc)
    return sorted(out)


_STARTS = {}
# seed index per map for capped starts (the 96@8 InvMixColumns seed repairs fastest)
_SEED_INDEX = {'aes-invmixcolumns': 4}


def real_start(name, cap):
    """(target, values, state cap) of a real circuit for ``name`` (a seed, or a constructor root
    for maps without one).  With a cap the circuit is first lowered by the Python repair_to; the
    state cap is the depth reached (>= cap when the repair stopped above it), so depth repair
    then runs in "cap" mode against the real cap.  Cached."""
    key = (name, cap)
    if key in _STARTS:
        return _STARTS[key]
    target = load_target(name)
    seeds = fixtures.seeds(target)
    if seeds:
        values = seeds[_SEED_INDEX.get(name, 0) % len(seeds)].load(target.n_inputs).masks()
    else:
        from xorflux9.moves.construct import build_root
        values = build_root('paar', target, random.Random(1))[0]
    vs = ValueSet(target.n_inputs, target.rows, values, cap=None)
    vs.trim()
    state_cap = None
    if cap is not None:
        if vs.depth() > cap:
            depth.DepthRepair(build()).repair_to(vs, cap, random.Random(5), Budget(10 ** 6), 8)
        state_cap = max(cap, vs.depth())
    out = (target, sorted(vs.key()), state_cap)
    _STARTS[key] = out
    return out


def sparse_target(n, m, seed):
    """A sparse map over n inputs (rows of 2-6 bits): small circuits at the wide widths."""
    r = random.Random(seed)
    rows = []
    for _ in range(m):
        row = 0
        for i in r.sample(range(n), r.randint(2, 6)):
            row |= 1 << i
        rows.append(row)
    return Target.make('sparse%d' % n, n, rows)


def make_pair(mod, target, values, cap, pairsums=True, l1=None):
    P = ValueSet(target.n_inputs, target.rows, values, cap=cap, pairsums=pairsums)
    N = mod.ValueSet(target.n_inputs, target.rows, values, cap=cap, pairsums=pairsums)
    P.trim()
    N.trim()
    if l1 is not None:
        a = P.restrict_level1(l1)
        b = N.restrict_level1(l1)
        assert not a and not b, (a, b)
    return P, N


def level1_allowed(P, r):
    """Every weight-2 value of U plus a few random pairs (never offending)."""
    allowed = {v for v in P.key() if v.bit_count() == 2}
    for _ in range(r.randint(0, 6)):
        i, j = r.sample(range(P.n), 2)
        allowed.add((1 << i) | (1 << j))
    return allowed


def compare_states(case, P, N, label, full=False):
    case.assertEqual(P.key(), N.key(), label + ': U')
    case.assertEqual(P.count(), N.count(), label + ': count')
    case.assertEqual(P.depth(), N.depth(), label + ': depth')
    if full:
        case.assertEqual(dict(P.level), N.level_dict(), label + ': levels')
        case.assertEqual(dict(P.par), N.par_dict(), label + ': witnesses')
        N.check()                     # raises AssertionError on a broken invariant


# ------------------------------------------------------------------------------ chains
class Chain:
    """One move on a Python and a native state from the same start, stepped in lockstep."""

    def __init__(self, case, mod, cls, settings, objective, target, values, cap, rnd,
                 pairsums=True, l1=None, label='', commit_p=0.5):
        self.case = case
        self.commit_p = commit_p
        self.mod = mod
        self.cls = cls
        self.settings = settings
        self.objective = objective
        self.target = target
        self.rnd = rnd
        self.label = label
        self.P, self.N = make_pair(mod, target, values, cap, pairsums, l1)
        self.move = cls(settings)
        self.params = native_state.move_params(settings, objective, target)
        self.handle = mod.configure(cls.name, self.params)
        self.handle.load_memory(self.move.state())
        self.reasons = {}
        self.edits = 0

    def swap_memory(self):
        """Checkpoint both memories to JSON and load each into a fresh instance of the other
        backend's twin."""
        dp = json.loads(json.dumps(self.move.state()))
        dn = json.loads(json.dumps(self.handle.memory()))
        self.case.assertEqual(canon(dp), canon(dn), self.label + ': memory json')
        move = self.cls(self.settings)
        move.load_state(dn)
        handle = self.mod.configure(self.cls.name, self.params)
        handle.load_memory(dp)
        self.case.assertEqual(canon(move.state()), canon(handle.memory()),
                              self.label + ': reloaded memory')
        self.move, self.handle = move, handle

    def step(self, i):
        case, r, P, N = self.case, self.rnd, self.P, self.N
        label = '%s step %d' % (self.label, i)
        seed = r.getrandbits(63)
        bp, bn = random_budget(r)
        work0 = bp.used
        phase = r.choice(PHASES)
        rp = random.Random(seed)
        ctx = MoveContext(state=P, target=self.target, objective=self.objective, best_key=(),
                          rng=rp, cfg=self.move.cfg, budget=bp, phase=phase,
                          settings=self.settings)
        prop = self.move.propose(ctx)
        use_seed = r.random() < 0.5
        rn = seed if use_seed else random.Random(seed)
        out = N.propose(self.handle, rn, bn, phase, [r.randint(0, 9), 3])
        case.assertEqual(prop is None, out is None, label)
        if prop is None:
            return
        jn, tn, wn, det = out
        if canon(prop.trace) != canon(tn):
            case.fail('%s: trace differs\n python %r\n native %r' % (label, prop.trace, tn))
        case.assertEqual(prop.work, wn, label + ': work')
        case.assertEqual(prop.work, bp.used - work0, label)
        case.assertEqual(prop.deterministic, det, label)
        case.assertEqual(bp.used, bn.used, label + ': budget')
        case.assertEqual(bp.exhausted(), bn.exhausted(), label + ': budget state')
        if not use_seed:
            case.assertEqual(rp.getstate(), rn.getstate(), label + ': rng')
        case.assertEqual(prop.journal is None, jn is None, label + ': journal')
        reason = prop.trace.get('reason', 'edit')
        self.reasons[reason] = self.reasons.get(reason, 0) + 1
        if prop.journal is not None:
            self.edits += 1
            case.assertEqual(prop.journal.changes(), jn.changes(), label + ': changes')
            compare_states(case, P, N, label + ' (proposed)')
            if r.random() < self.commit_p:
                P.commit(prop.journal)
                N.commit(jn)
            else:
                P.rollback(prop.journal)
                N.rollback(jn)
        compare_states(case, P, N, label, full=(i % 25 == 0))
        if canon(self.move.state()) != canon(self.handle.memory()):
            case.fail('%s: memory differs' % label)


def random_case(r, mod_ok_n=12):
    """(target, values, cap, objective) of a random small map."""
    n = r.randint(4, mod_ok_n)
    m = r.randint(2, n + 2)
    target = random_target(n, m, density=r.choice([0.3, 0.5, 0.7]), seed=r.getrandbits(30))
    if r.random() < 0.5:
        values = naive_values(target, r)
    else:
        from xorflux9.moves.construct import build_root
        values = build_root(r.choice(['paar', 'naive', 'bp']), target, random.Random(r.getrandbits(30)))[0]
    vs = ValueSet(n, target.rows, values)
    vs.trim()
    d = vs.depth()
    x = r.random()
    if x < 0.35:
        cap = None
    elif x < 0.7:
        cap = d + r.choice([0, 1, 2])
    else:
        cap = max(d, 1) + 5
    kind = 'depth_then_gates' if r.random() < 0.2 else 'gates'
    y = r.random()
    if y < 0.3:
        real = None
    else:
        real = max(0, d - r.choice([0, 1, 2, 3]))
    obj = Objective(kind, depth_cap=real, soft_depth_slack=r.choice([0, 1, 2]))
    return target, values, cap, obj


REAL_CASES = (
    # (map, cap, width-for-module)
    ('aes-mixcolumns', None), ('aes-mixcolumns', 3), ('aes-mixcolumns', 4), ('aes-mixcolumns', 5),
    ('aes-invmixcolumns', 5), ('aes-invmixcolumns', 6), ('aes-invmixcolumns', None),
    ('joltik', 3), ('joltik', 5), ('fox-mu4', None), ('fox-mu8', 10), ('aes-sbox-bottom', None),
    ('khazad', None), ('aria', None),
)


class FunctionLevel(unittest.TestCase):
    """reconstruct and greedy on banks, Python vs native (test hooks)."""

    def run_banks(self, mod, target, values, cap, r, trials, label):
        P, N = make_pair(mod, target, values, cap, pairsums=r.random() < 0.5)
        settings = build(layers=[('t', rebuild_knobs(r))])
        hrec = mod.configure('native.rebuild.reconstruct',
                             native_state.move_params(settings, Objective(), target))
        hgr = mod.configure('native.rebuild.greedy', {})
        view = settings.view('moves.rebuild')
        inputs = list(P.inputs)
        checked = 0
        for t in range(trials):
            lab = '%s trial %d' % (label, t)
            witness = rebuild.witness_recipes(P)
            values0 = P.values()
            pop = values0 + inputs
            extras = set()
            for _ in range(r.choice([0, 5, 30, 80])):
                m = r.choice(pop) ^ r.choice(pop)
                if m.bit_count() > 1:
                    extras.add(m)
            jp, jn = P.journal(), N.journal()
            for m in sorted(extras):
                P.add(m)
                N.add(m)
            compare_states(self, P, N, lab + ' bank')
            # greedy
            cost = {}
            for m in sorted(extras):
                if r.random() < 0.7:
                    cost[m] = r.choice([0, 1, 2, 3])
            for v in r.sample(values0, min(len(values0), r.randint(0, 5))):
                cost[v] = r.choice([2, 3, 1.5])
            noise = r.choice([0.0, 0.0625, 0.5])
            seed = r.getrandbits(63)
            rp, rn = random.Random(seed), random.Random(seed)
            g = rebuild.greedy(P, cost, rp, noise)
            out = N.propose(hgr, rn, Budget(), 'plateau', [noise, [[k, v] for k, v in cost.items()]])
            self.assertEqual(None if g is None else sorted(g), out[1]['chosen'], lab + ' greedy')
            self.assertEqual(rp.getstate(), rn.getstate(), lab + ' greedy rng')
            # reconstruct
            d = P.depth()
            caps = [None, P.cap, d, (d or 0) - 1, (d or 0) - 2, rebuild_min_depth(P)]
            cap_arg = r.choice(caps)
            if cap_arg is not None and cap_arg < 0:
                cap_arg = 0
            pref = None
            if r.random() < 0.7:
                pref = dict(cost)
                if r.random() < 0.3:
                    for k in list(pref)[:3]:
                        pref[k] = r.choice([0.5, 2.25, 7])
            incs = []
            if r.random() < 0.6:
                incs.append(witness)
            if g is not None and r.random() < 0.6:
                incs.append(rebuild.recipes_within(P, g))
            max_states = r.choice([0, 1, 5, 40, 200, 800])
            params = rebuild.DeadlineParams(view, max_states=max_states)
            seed = r.getrandbits(63)
            rp, rn = random.Random(seed), random.Random(seed)
            bp, bn = random_budget(r, limit_small=300)
            w0 = bp.used
            res, stats = rebuild.reconstruct(P, rp, params, bp, cap=cap_arg, preferred=pref,
                                             incumbents=incs)
            out = N.propose(hrec, rn, bn, 'plateau',
                            [cap_arg, max_states,
                             None if pref is None else [[k, v] for k, v in pref.items()],
                             [[[v, a] for v, a in inc.items()] for inc in incs]])
            _, tr, work, _ = out
            self.assertEqual(None if res is None else sorted(res), tr['chosen'], lab + ' chosen')
            if canon(stats) != canon(tr['stats']):
                self.fail('%s: stats\n python %r\n native %r' % (lab, stats, tr['stats']))
            self.assertEqual(rp.getstate(), rn.getstate(), lab + ' rng')
            self.assertEqual(bp.used, bn.used, lab + ' budget')
            self.assertEqual(work, bp.used - w0, lab + ' work')
            compare_states(self, P, N, lab + ' untouched')
            checked += 1
            if res is not None and r.random() < 0.3:
                rebuild.commit_choice(P, res)
                N.retain(set(tr['chosen']))        # commit_choice on the native side
                N.trim()
                compare_states(self, P, N, lab + ' committed')
            if r.random() < 0.5:
                P.rollback(jp)
                N.rollback(jn)
            else:
                P.commit(jp)
                N.commit(jn)
            compare_states(self, P, N, lab + ' after', full=(t % 10 == 0))
        return checked

    def test_random_banks(self):
        mod = module_for(12)
        total = 0
        for i in range(40 * FUZZ):
            r = random.Random(rseed('fbank', i))
            target, values, cap, _ = random_case(r)
            total += self.run_banks(mod, target, values, cap, r, 8, 'random %d' % i)
        self.assertGreater(total, 200)

    def test_real_banks(self):
        for name, cap in (('joltik', None), ('joltik', 5), ('aes-invmixcolumns', 6),
                          ('aes-mixcolumns', 4), ('fox-mu4', None), ('fox-mu8', None),
                          ('aria', None)):
            target, values, scap = real_start(name, cap)
            mod = module_for(target.n_inputs)
            r = random.Random(rseed('rbank', name, cap))
            self.run_banks(mod, target, values, scap, r, 4 * FUZZ, '%s cap %s' % (name, scap))


def rebuild_min_depth(P):
    from xorflux9.core.target import min_depth
    return min_depth(P.targets)


class ProposalLevel(unittest.TestCase):
    """lns.rebuild and depth.repair chains, Python vs native."""

    def run_random(self, cls, knobs, chains, steps, tag, commit_p=0.5):
        mod = module_for(12)
        totals = {}
        edits = 0
        for i in range(chains * FUZZ):
            r = random.Random(rseed(tag, i))
            target, values, cap, obj = random_case(r)
            settings = make_settings(r, knobs(r))
            l1 = None
            if r.random() < 0.15:
                vs = ValueSet(target.n_inputs, target.rows, values, cap=cap)
                vs.trim()
                l1 = level1_allowed(vs, r)
            ch = Chain(self, mod, cls, settings, obj, target, values, cap, r,
                       pairsums=r.random() < 0.6, l1=l1, commit_p=commit_p,
                       label='%s %d (n %d cap %s obj %s/%s)' % (tag, i, target.n_inputs, cap,
                                                               obj.kind, obj.depth_cap))
            for s in range(steps):
                ch.step(s)
                if s % 17 == 16:
                    ch.swap_memory()
            for k, v in ch.reasons.items():
                totals[k] = totals.get(k, 0) + v
            edits += ch.edits
        return totals, edits

    def test_lns_random(self):
        totals, edits = self.run_random(lns.LNSRebuild, lns_knobs, 60, 40, 'lns')
        self.assertGreater(edits, 300, totals)

    def test_depth_random(self):
        # a low commit rate keeps the chains above their minimum depth
        totals, edits = self.run_random(depth.DepthRepair, depth_knobs, 60, 30, 'depth',
                                        commit_p=0.1)
        self.assertGreater(edits, 150, totals)
        # (rebuild_failed is unreachable in depth.repair: reconstruct returns None only for a
        # target above the goal, which bank_too_deep has already ruled out)
        for reason in ('bank_too_deep', 'no_goal', 'goal_below_popcount_bound'):
            self.assertIn(reason, totals)

    def run_real(self, cls, knobs_fn, steps, tag):
        for name, cap in REAL_CASES:
            target, values, scap = real_start(name, cap)
            mod = module_for(target.n_inputs)
            r = random.Random(rseed(tag, name, cap))
            for variant in range(2):
                knobs = knobs_fn(r) if variant else {}
                if variant == 0 and cls is lns.LNSRebuild:
                    knobs = {LNS + 'deadline_p': 0.25}
                settings = make_settings(r, knobs)
                d = ValueSet(target.n_inputs, target.rows, values, cap=scap).depth()
                real = None if cap is None else max(0, cap - r.choice([0, 1]))
                if cls is depth.DepthRepair and variant == 1:
                    real = max(0, d - 1)
                obj = Objective(r.choice(['gates', 'gates', 'depth_then_gates']),
                                depth_cap=real, soft_depth_slack=1 if real is not None else 0)
                ch = Chain(self, mod, cls, settings, obj, target, values, scap, r,
                           pairsums=variant == 0,
                           label='%s %s cap %s/%s v%d' % (tag, name, cap, scap, variant),
                           commit_p=0.5 if cls is lns.LNSRebuild else 0.15)
                n_steps = steps if target.n_inputs <= 32 else max(4, steps // 3)
                for s in range(n_steps * FUZZ):
                    ch.step(s)
                    if s % 9 == 8:
                        ch.swap_memory()

    def test_lns_real(self):
        self.run_real(lns.LNSRebuild, lns_knobs, 12, 'lnsreal')

    def test_depth_real(self):
        self.run_real(depth.DepthRepair, depth_knobs, 8, 'depthreal')

    def test_wide_widths(self):
        """128- and 256-bit modules: a sparse map over 100 and 200 inputs."""
        for n, m in ((100, 14), (200, 14)):
            target = sparse_target(n, m, n)
            mod = module_for(n)
            values = naive_values(target, random.Random(n))
            for cls, knobs in ((lns.LNSRebuild, lns_knobs), (depth.DepthRepair, depth_knobs)):
                for v in range(3 * FUZZ):
                    r = random.Random(rseed('wide', n, cls.name, v))
                    vs = ValueSet(n, target.rows, values)
                    vs.trim()
                    cap = r.choice([None, vs.depth() + 1])
                    obj = Objective(depth_cap=max(0, vs.depth() - 1), soft_depth_slack=1)
                    ch = Chain(self, mod, cls, make_settings(r, knobs(r)), obj, target, values,
                               cap, r, label='wide %d %s %d' % (n, cls.name, v))
                    for s in range(25):
                        ch.step(s)
                        if s % 11 == 10:
                            ch.swap_memory()


class RepairTo(unittest.TestCase):
    """DepthRepair.repair_to against the native body (the engine's seed repair)."""

    def check(self, target, values, goal, tries, r, label, settings=None):
        mod = module_for(target.n_inputs)
        settings = settings or build(layers=[('t', depth_knobs(r))])
        P, N = make_pair(mod, target, values, None, pairsums=r.random() < 0.5)
        if not P.ok():
            return None
        mover = depth.DepthRepair(settings)
        run = native_state.native_repair_to(N, settings, Objective(), target)
        self.assertIsNotNone(run)
        seed = r.getrandbits(32)
        rp, rn = random.Random(seed), random.Random(seed)
        limit = r.choice([None, 10 ** 7, r.randint(1, 3000)])
        bp, bn = Budget(limit, None, None, 128), Budget(limit, None, None, 128)
        okp = mover.repair_to(P, goal, rp, bp, tries)
        okn = run(N, goal, rn, bn, tries)
        self.assertEqual(okp, okn, label)
        self.assertEqual(rp.getstate(), rn.getstate(), label + ': rng')
        self.assertEqual(bp.used, bn.used, label + ': budget')
        compare_states(self, P, N, label, full=True)
        return okp

    def test_random(self):
        outcomes = {}
        for i in range(40 * FUZZ):
            r = random.Random(rseed('repair', i))
            target, values, _, _ = random_case(r)
            vs = ValueSet(target.n_inputs, target.rows, values)
            d = vs.depth()
            if d is None:
                continue
            goal = max(0, d - r.choice([0, 1, 2, 3]))
            ok = self.check(target, values, goal, r.randint(1, 4), r, 'repair %d' % i)
            outcomes[ok] = outcomes.get(ok, 0) + 1
        self.assertGreater(outcomes.get(True, 0), 5, outcomes)

    def test_real_seeds(self):
        for name, goal, tries in (('aes-invmixcolumns', 6, 8), ('joltik', 4, 4),
                                  ('fox-mu4', 9, 3), ('aes-invmixcolumns', 5, 2)):
            target = load_target(name)
            seed = fixtures.seeds(target)[0]
            r = random.Random(rseed('repairreal', name, goal))
            self.check(target, seed.load(target.n_inputs).masks(), goal, tries, r,
                       '%s -> %d' % (name, goal), settings=build())


# ------------------------------------------------------------------------------ E3
class EngineE3(unittest.TestCase):
    """The engine with native LNS/depth bodies against the Python engine."""

    @classmethod
    def setUpClass(cls):
        module_for(64)
        from xorflux9.tests import test_native_engine as tne
        cls.tne = tne

    def run_pair(self, label, target, objective, assignments, seed=None, steps=E3_STEPS,
                 rng_seed=7, resume_at=None):
        tne = self.tne
        a, ra, _ = tne.make('python', target, objective, assignments, seed, rng_seed)
        b, rb, _ = tne.make('native', target, objective, assignments, seed, rng_seed)
        self.assertTrue(native_state.is_native(b.state), label)
        self.assertEqual(a.state.key(), b.state.key(), label + ': initial state')
        phases = {}
        moves = {}
        for i in range(steps):
            sa = a.step()
            sb = b.step()
            if sa != sb or a.state.key() != b.state.key():
                self.fail('%s: step %d differs:\n python %r\n native %r' % (label, i + 1, sa, sb))
            phases[sa.phase] = phases.get(sa.phase, 0) + 1
            moves[sa.move] = moves.get(sa.move, 0) + 1
            if resume_at is not None and i + 1 == resume_at:
                da = json.loads(json.dumps(a.checkpoint()))
                db = json.loads(json.dumps(b.checkpoint()))
                db.pop('backend', None)
                self.assertEqual(tne.clean_checkpoint(da), tne.clean_checkpoint(db),
                                 label + ': checkpoint')
                b = type(b).resume(da, target, objective, b.settings,
                                   recorder=tne.Recorder(b.settings))
                a = type(a).resume(db, target, objective, a.settings,
                                   recorder=tne.Recorder(a.settings))
                self.assertTrue(native_state.is_native(b.state))
        self.assertEqual(a.rng.getstate(), b.rng.getstate(), label + ': engine rng')
        self.assertEqual(tne.clean_checkpoint(a.checkpoint()), tne.clean_checkpoint(b.checkpoint()),
                         label + ': final checkpoint')
        if resume_at is None:
            self.assertEqual(ra.kept, rb.kept, label + ': events')
        natives = [m.name for m in b._moves if getattr(m, '_xf_native_body', None) is not None]
        if os.environ.get('XF9_VERBOSE'):
            print('\n%s: %d steps, phases %s, moves %s, native bodies %s'
                  % (label, steps, phases, moves, natives))
        return phases, moves, natives, (ra, rb)

    LNS_HEAVY = ('moves.lns.rebuild.weight=8.0', 'moves.lns.rebuild.burst_weight=4.0',
                 'moves.lns.rebuild.deadline_p=0.3', 'moves.depth.repair.weight=3.0',
                 'moves.depth.repair.burst_weight=2.0')

    def test_random_maps(self):
        for i, (n, m, cap) in enumerate(((8, 8, None), (10, 10, 4), (12, 9, 5))):
            target = random_target(n, m, seed=30 + i)
            obj = Objective('gates', depth_cap=cap, soft_depth_slack=2 if cap else 0)
            phases, moves, natives, _ = self.run_pair(
                'random %dx%d cap %s' % (n, m, cap), target, obj,
                ('restart.stall_proposals=120',) + self.LNS_HEAVY, rng_seed=11 + i)
            self.assertIn('lns.rebuild', natives)
            self.assertIn('depth.repair', natives)

    def test_joltik_resume(self):
        target = load_target('joltik')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective('gates', depth_cap=4, soft_depth_slack=1)
        phases, moves, natives, _ = self.run_pair(
            'joltik cap 4', target, obj, ('restart.stall_proposals=80',) + self.LNS_HEAVY,
            seed=seed, resume_at=E3_STEPS // 2)

    def test_deep_seed_repair_and_repair_phase(self):
        target = load_target('aes-invmixcolumns')
        seed = next(s for s in fixtures.seeds(target) if s.gates == 88)
        obj = Objective('gates', depth_cap=6, soft_depth_slack=1)
        phases, moves, natives, (ra, rb) = self.run_pair(
            'invmixcolumns 88@19 cap 6', target, obj,
            ('restart.stall_proposals=150',) + self.LNS_HEAVY, seed=seed.load(target.n_inputs),
            steps=max(100, E3_STEPS))
        evs = [ev for ev, _ in rb.kept]
        self.assertIn('seed_repaired', evs)
        self.assertIn('repair', phases, phases)

    def test_mixcolumns_soft_slack(self):
        target = load_target('aes-mixcolumns')
        obj = Objective('gates', depth_cap=4, soft_depth_slack=2)
        phases, moves, natives, _ = self.run_pair(
            'mixcolumns cap 4 slack 2', target, obj,
            ('restart.stall_proposals=100',) + self.LNS_HEAVY, rng_seed=5,
            resume_at=E3_STEPS // 3)

    def test_fox_mu4_depth_then_gates(self):
        target = load_target('fox-mu4')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective('depth_then_gates', depth_cap=None)
        self.run_pair('fox-mu4 depth_then_gates', target, obj,
                      ('restart.stall_proposals=200',) + self.LNS_HEAVY, seed=seed,
                      steps=max(100, E3_STEPS // 2))


# ------------------------------------------------------------------------------ existing tests
class ExistingMoveTestsNative(unittest.TestCase):
    """tests/test_moves_local_controls.py and tests/test_moves_local_random.py on native states."""

    def test_existing_suites_on_native_states(self):
        module_for(64)
        from xorflux9.moves import walk
        from xorflux9.tests import test_moves_local_controls as C
        from xorflux9.tests import test_moves_local_random as R
        from xorflux9.tests import test_moves_local_util as U

        def native_vs(n, rows, values=(), cap=None, pairsums=False):
            return module_for(n).ValueSet(n, rows, list(values), cap=cap, pairsums=pairsums)

        def make_state(n, rows, values, cap=None, pairsums=True):
            vs = native_vs(n, rows, values, cap=cap, pairsums=pairsums)
            vs.trim()
            return vs

        orig_check = U.check_state

        def check_state(case, target, vs, cap):
            if native_state.is_native(vs):
                vs.check()
                py = native_state.python_state(vs)
                orig_check(case, target, py, cap)
                case.assertEqual(vs.size(), py.size())
            else:
                orig_check(case, target, vs, cap)

        def rebuilt(vs):
            return native_vs(vs.n, vs.rows, vs.values(), cap=vs.cap, pairsums=vs.pairsums)

        used = {'native': 0}
        patches = [mock.patch.object(U, 'make_state', make_state),
                   mock.patch.object(U, 'check_state', check_state),
                   mock.patch.object(R, 'check_state', check_state),
                   mock.patch.object(R, 'ValueSet', native_vs),
                   mock.patch.object(R, 'rebuilt', rebuilt)]
        for cls in (lns.LNSRebuild, depth.DepthRepair, walk.RemoveOne, walk.Expand):
            orig = cls.propose

            def routed(self, ctx, _orig=orig):
                if native_state.is_native(ctx.state):
                    if self.name in ('lns.rebuild', 'depth.repair'):
                        used['native'] += 1
                    return native_state.propose_on(self, ctx)
                return _orig(self, ctx)
            patches.append(mock.patch.object(cls, 'propose', routed))
        for cls in (lns.LNSRebuild, depth.DepthRepair):
            # move memory as the engine reads and writes it (native_state.move_state /
            # load_move_state): the native body's once the move ran natively
            orig_state, orig_load = cls.state, cls.load_state

            def state(self, _orig=orig_state):
                body = getattr(self, '_xf_native_body', None)
                return body[1].handle.memory() if body is not None else _orig(self)

            def load_state(self, data, _orig=orig_load):
                _orig(self, data)
                body = getattr(self, '_xf_native_body', None)
                if body is not None:
                    body[1].handle.load_memory(data)
            patches.append(mock.patch.object(cls, 'state', state))
            patches.append(mock.patch.object(cls, 'load_state', load_state))
        loader = unittest.TestLoader()
        suite = unittest.TestSuite()
        for tc in (C.ToyControls, C.ExpandControl, C.DepthControl, R.RandomChains, R.LNSState,
                   R.RealSeeds):
            suite.addTests(loader.loadTestsFromTestCase(tc))
        suite.addTest(C.DeadlineControls('test_lns_deadline_strategy'))
        for p in patches:
            p.start()
        try:
            result = unittest.TestResult()
            suite.run(result)
        finally:
            for p in reversed(patches):
                p.stop()
        problems = [(str(t), tb) for t, tb in result.failures + result.errors]
        self.assertFalse(problems, '\n'.join('%s\n%s' % p for p in problems))
        print("existing tests run natively:", result.testsRun, "native proposals:", used["native"], "skipped:", len(result.skipped))
        self.assertGreater(result.testsRun, 15)
        self.assertGreater(used['native'], 200)


if __name__ == '__main__':
    unittest.main()
