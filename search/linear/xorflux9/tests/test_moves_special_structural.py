"""Structural moves (``moves/structural.py``) and the vendored kernels (``xorflux9/vendor``).

* vendoring: each copy names its origin and the hash of the file it was copied from;
* move positive controls: on small 1-minimal value sets (nothing removable) each move finds a
  smaller circuit; the edit is journaled (rollback restores the state exactly), verified,
  within the cap and marked ``deterministic=False``;
* defaults: translate 0.2, cores 0.2, neither in the burst phase.
"""
import random
import unittest
from pathlib import Path

from xorflux9.config.settings import for_sections
from xorflux9.core.budget import Budget
from xorflux9.core.circuit import verify
from xorflux9.core.valueset import ValueSet
from xorflux9.moves import structural
from xorflux9.moves.base import REGISTRY, MoveContext

PACKAGE = Path(__file__).resolve().parents[1]
VENDOR = PACKAGE / "vendor"
MOVES = {"translate": structural.Translate, "cores": structural.Cores}

# Small 1-minimal chains where each move must find a smaller circuit:
# (n, rows, cap, values, gates). Found by random search over 4..7 inputs; each succeeded for
# at least 4 of 5 RNG seeds.
CONTROLS = {
    "translate": [(6, [27, 11, 29], None, [3, 11, 20, 27, 28, 29], 6),
                  (5, [21, 13, 28, 15], 3, [13, 15, 17, 19, 20, 21, 28], 7)],
    "cores": [(5, [19, 31], 3, [3, 19, 24, 28, 31], 5),
              (5, [14, 29], 4, [6, 7, 14, 18, 21, 29], 6)],
}


def settings(**overrides):
    return for_sections(*structural.KNOBS, overrides=overrides)


def generous():
    """Longer kernel limits so the controls do not depend on machine speed."""
    return settings(**{f"moves.structural.{name}.max_seconds": 1.0 for name in MOVES})


def run(move, state, seed):
    ctx = MoveContext(state=state, target=(state.n, state.rows), objective=None,
                      best_key=(state.size(),), rng=random.Random(seed), cfg=move.cfg,
                      budget=Budget(None))
    return move.propose(ctx)


class Vendoring(unittest.TestCase):
    def test_headers_name_origin_and_hash(self):
        # The origins (an earlier version's kernels) are not part of this repository; each copy
        # must still name its origin and the SHA-256 of the file it was copied from.
        paths = sorted(VENDOR.glob("v*_*.py"))
        self.assertEqual(len(paths), 2)
        for path in paths:
            with self.subTest(file=path.name):
                head = path.read_text().splitlines()[:3]
                self.assertRegex(head[0], r"^# Vendored for xorflux9 from \S+$")
                self.assertRegex(head[1], r"^# Origin sha256: [0-9a-f]{64}$")


class MoveControls(unittest.TestCase):
    def test_each_move_finds_its_known_improvement(self):
        cfg = generous()
        for name, cases in CONTROLS.items():
            move = MOVES[name](cfg)
            for n, rows, cap, values, gates in cases:
                with self.subTest(move=name, rows=rows, cap=cap):
                    state = ValueSet(n, rows, values, cap=cap)
                    state.trim()
                    self.assertEqual(state.size(), gates)
                    self.assert_one_minimal(state)
                    key = state.key()
                    improved = 0
                    for seed in range(5):
                        proposal = run(move, state, seed)
                        self.assertIsNotNone(proposal)
                        self.assertFalse(proposal.deterministic)
                        self.assertEqual(proposal.move, move.name)
                        self.assertIn(move.kernel, proposal.trace["components"])
                        if proposal.journal is None:
                            self.assertEqual(state.key(), key)
                            continue
                        self.assertTrue(state.ok())
                        if cap is not None:
                            self.assertLessEqual(state.depth(), cap)
                        out, _ = state.gates()
                        self.assertTrue(verify(out, (n, rows), cap).ok)
                        improved += state.size() < gates
                        state.rollback(proposal.journal)
                        self.assertEqual(state.key(), key)
                        self.assertEqual(state.size(), gates)
                    state.check()
                    self.assertGreater(improved, 0)

    def assert_one_minimal(self, state):
        """No single non-target value can be removed (so walk's remove-1 cannot help)."""
        for v in state.values():
            if v in state.tset:
                continue
            j = state.journal()
            state.remove([v])
            ok = state.ok()
            state.rollback(j)
            self.assertFalse(ok, f"{v} is removable")

    def test_commit_keeps_the_edit(self):
        n, rows, cap, values, gates = CONTROLS["translate"][0]
        state = ValueSet(n, rows, values, cap=cap)
        move = structural.Translate(generous())
        for seed in range(5):
            proposal = run(move, state, seed)
            if proposal.journal is not None and state.size() < gates:
                state.commit(proposal.journal)
                break
        self.assertLess(state.size(), gates)
        state.check()
        self.assertEqual(ValueSet(n, rows, state.values(), cap=cap).size(), state.size())

    def test_trace_and_work(self):
        n, rows, cap, values, gates = CONTROLS["cores"][0]
        state = ValueSet(n, rows, values, cap=cap)
        move = structural.Cores(generous())
        proposal = run(move, state, 0)
        self.assertGreaterEqual(proposal.work, 1)
        for key in ("components", "params", "kernel", "kernel_seconds"):
            self.assertIn(key, proposal.trace)
        self.assertEqual(proposal.trace["params"]["max_roots"], 4)
        if proposal.journal is not None:
            self.assertTrue(proposal.trace["added"] or proposal.trace["removed"])

    def test_real_seed_proposals_are_valid(self):
        from xorflux9.core.target import load_target
        target = load_target("joltik")
        masks = target.seeds[0].load(target.n_inputs).masks()
        cfg = settings()
        for name, cls in MOVES.items():
            move = cls(cfg)
            for cap in (None, 8):
                with self.subTest(move=name, cap=cap):
                    state = ValueSet(target.n_inputs, target.rows, masks, cap=cap)
                    state.trim()
                    key = state.key()
                    for seed in range(2):
                        proposal = run(move, state, seed)
                        if proposal is None or proposal.journal is None:
                            continue
                        self.assertTrue(state.ok())
                        if cap is not None:
                            self.assertLessEqual(state.depth(), cap)
                        state.rollback(proposal.journal)
                        self.assertEqual(state.key(), key)


def work_settings(rate=None, **overrides):
    """budget = work for both moves (optionally with a ``work_rate``)."""
    extra = {f"moves.structural.{name}.budget": "work" for name in MOVES}
    if rate is not None:
        extra.update({f"moves.structural.{name}.work_rate": rate for name in MOVES})
    extra.update(overrides)
    return settings(**extra)


def _strip(obj):
    """A trace without its measured times."""
    if isinstance(obj, dict):
        return {k: _strip(v) for k, v in obj.items()
                if k not in ("kernel_seconds", "elapsed_seconds", "elapsed_s")}
    if isinstance(obj, list):
        return [_strip(v) for v in obj]
    return obj


class WorkBudget(unittest.TestCase):
    """``moves.structural.*.budget = work``: every kernel clock read is virtual time (work
    ticks / work_rate), so a proposal is a function of its inputs and RNG only."""

    def test_default_is_seconds(self):
        cfg = settings()
        for name in MOVES:
            self.assertEqual(cfg[f"moves.structural.{name}.budget"], "seconds")
            self.assertEqual(cfg[f"moves.structural.{name}.work_rate"], structural.WORK_RATE)

    def test_proposals_replay_exactly(self):
        from xorflux9.core.target import load_target
        target = load_target("joltik")
        masks = target.seeds[0].load(target.n_inputs).masks()
        cfg = work_settings()
        for name, cls in MOVES.items():
            for cap in (None, 8):
                with self.subTest(move=name, cap=cap):
                    state = ValueSet(target.n_inputs, target.rows, masks, cap=cap)
                    state.trim()
                    key = state.key()
                    for seed in range(3):
                        out = []
                        for _ in range(2):
                            proposal = run(cls(cfg), state, seed)
                            self.assertTrue(proposal.deterministic)
                            out.append((_strip(proposal.trace), proposal.work,
                                        sorted(state.key())))
                            if proposal.journal is not None:
                                state.rollback(proposal.journal)
                            self.assertEqual(state.key(), key)
                        self.assertEqual(out[0], out[1])
                        self.assertGreater(out[0][0]["kernel"]["work"], 0)

    def test_work_limit_binds(self):
        """A tiny budget stops the kernel early, a larger one lets it run more trials: the
        limit is the work, not the machine's speed."""
        from xorflux9.core.target import load_target
        target = load_target("joltik")
        masks = target.seeds[0].load(target.n_inputs).masks()
        state = ValueSet(target.n_inputs, target.rows, masks, cap=None)
        state.trim()
        attempted = {}
        for rate in (1e5, 1e9):
            proposal = run(structural.Translate(work_settings(rate)), state, 1)
            if proposal.journal is not None:
                state.rollback(proposal.journal)
            attempted[rate] = proposal.trace["kernel"]["attempted"]
        self.assertLess(attempted[1e5], attempted[1e9])
        self.assertEqual(attempted[1e9], 8)       # root_trials, the trial limit

    def test_positive_controls_in_work_mode(self):
        """The known improvements are found under the default work rate as well."""
        cfg = work_settings(**{f"moves.structural.{name}.max_seconds": 1.0 for name in MOVES})
        for name, cases in CONTROLS.items():
            for n, rows, cap, values, gates in cases:
                with self.subTest(move=name, rows=rows, cap=cap):
                    state = ValueSet(n, rows, values, cap=cap)
                    state.trim()
                    improved = 0
                    for seed in range(5):
                        proposal = run(MOVES[name](cfg), state, seed)
                        self.assertTrue(proposal.deterministic)
                        if proposal.journal is not None:
                            improved += state.size() < gates
                            state.rollback(proposal.journal)
                    self.assertGreater(improved, 0)

    def test_generous_work_clock_matches_the_unbounded_kernel(self):
        """With limits that never bind, the work clock changes nothing: a work-bounded call
        with a generous budget returns what the kernel returns with a frozen clock (no limit
        at all; a real clock could bind on a loaded machine)."""
        from xorflux9.vendor import v2_deadline_search as ds, v2_structured_search as v2s

        class Frozen(ds.WorkClock):
            def __call__(self):
                return 0.0
        rng = random.Random(3)
        compared = 0
        for _ in range(60):
            n = rng.randrange(4, 9)
            vals = [1 << i for i in range(n)]
            for _ in range(rng.randrange(4, 25)):
                a, b = rng.sample(vals, 2)
                if a ^ b not in vals:
                    vals.append(a ^ b)
            live = vals[n:]
            if len(live) < 2:
                continue
            targets = rng.sample(live, min(len(live), 4))
            cap = rng.choice([None, 4, 6])
            if ds.earliest_witness(set(live), targets, inputs=vals[:n], cap=cap) is None:
                continue
            kind = rng.choice(["translate", "cores"])
            seed = rng.randrange(1 << 30)
            out = []
            for clock in (Frozen(), ds.WorkClock(1e15)):
                stats = {}
                r = v2s.propose(set(live), cap, rng=random.Random(seed), max_seconds=60,
                                root_trials=4, constructor_budget=60, kind=kind,
                                targets=targets, inputs=vals[:n], stats=stats,
                                source_depth_cap=cap, clock=clock)
                out.append((None if r is None else r["gates"],
                            {k: v for k, v in stats.items()
                             if k not in ("elapsed_seconds", "work")}))
            self.assertEqual(out[0], out[1])
            compared += 1
        self.assertGreater(compared, 30)


class WorkBudgetEngine(unittest.TestCase):
    """With budget = work the structural moves join the replayable engine runs: the same seed
    gives the same trajectory twice, and the native backend (where they run through the
    bridge) the same as the Python one (contract E3 with the moves on)."""

    ASSIGN = ("moves.structural.translate.budget=\"work\"", "moves.structural.cores.budget=\"work\"",
              *(f"moves.structural.{name}.{knob}=3.0" for name in ("translate", "cores")
                for knob in ("weight", "burst_weight")))

    def run_steps(self, backend, steps=150):
        from xorflux9.core.objective import Objective
        from xorflux9.core.target import load_target
        from xorflux9.tests.test_native_engine import make
        engine, _, _ = make(backend, load_target("joltik"), Objective("gates", depth_cap=5),
                            self.ASSIGN, None, 7)
        out = []
        for _ in range(steps):
            r = engine.step()
            out.append((r, sorted(engine.state.key())))
        moves = {r.move for r, _ in out}
        return out, moves

    def test_replay_and_backends_agree(self):
        from xorflux9.core import native_state
        a, moves = self.run_steps("python")
        self.assertTrue({"structural.translate", "structural.cores"} <= moves, moves)
        self.assertEqual(a, self.run_steps("python")[0])
        if native_state.load(64)[0] is None:
            self.skipTest("native kernel unavailable")
        self.assertEqual(a, self.run_steps("native")[0])


class KernelSpeedups(unittest.TestCase):
    """The speed-only rewrites of ``_earliest`` and ``_emit`` (v2_deadline_search) against
    the original code, kept here verbatim as the reference."""

    @staticmethod
    def earliest_ref(bank, inputs):
        levels = {m: 0 for m in inputs}
        parents = {}
        resolved = set(inputs)
        frontier = list(inputs)
        unresolved = sorted(set(bank) - resolved)
        level = 1
        while frontier and unresolved:
            newly = []
            remaining = []
            for value in unresolved:
                for a in frontier:
                    b = value ^ a
                    if b in resolved:
                        parents[value] = (a, b) if a < b else (b, a)
                        levels[value] = level
                        newly.append(value)
                        break
                else:
                    remaining.append(value)
            resolved.update(newly)
            frontier = newly
            unresolved = remaining
            level += 1
        return levels, parents

    @staticmethod
    def emit_ref(recipes, targets, inputs, cap):
        index = {m: i for i, m in enumerate(inputs)}
        depths = {m: 0 for m in inputs}
        colours = {m: 2 for m in inputs}
        gates = []
        live_recipes = {}
        for target in targets:
            stack = [(target, False)]
            while stack:
                value, exiting = stack.pop()
                colour = colours.get(value, 0)
                if exiting:
                    pair = recipes.get(value)
                    if pair is None:
                        return None
                    a, b = pair
                    if a not in index or b not in index or a == b or (a ^ b) != value:
                        return None
                    depth = 1 + max(depths[a], depths[b])
                    if cap is not None and depth > cap:
                        return None
                    index[value] = len(inputs) + len(gates)
                    depths[value] = depth
                    gates.append([index[a], index[b]])
                    live_recipes[value] = (a, b)
                    colours[value] = 2
                    continue
                if colour == 2:
                    continue
                if colour == 1:
                    return None
                pair = recipes.get(value)
                if pair is None or len(pair) != 2:
                    return None
                a, b = pair
                if a == b or (a ^ b) != value:
                    return None
                colours[value] = 1
                stack.append((value, True))
                stack.append((b, False))
                stack.append((a, False))
        if any(t not in index for t in targets):
            return None
        return {"masks": set(live_recipes), "gates": gates, "depths": depths,
                "recipes": live_recipes, "output_indices": [index[t] for t in targets],
                "depth": max(depths.values(), default=0), "stats": {}}

    def test_same_results_as_the_original(self):
        from xorflux9.vendor import v2_deadline_search as ds
        rng = random.Random(5)
        kinds = {"emit": 0, "none": 0}
        for _ in range(400):
            n = rng.randrange(3, 11)
            inputs = tuple(1 << i for i in range(n))
            bank = set(rng.sample(range(1, 1 << n), min(rng.randrange(2, 60), (1 << n) - 1)))
            bank -= set(inputs)
            ref = self.earliest_ref(bank, inputs)
            got = ds._earliest(bank, inputs)
            self.assertEqual(ref, got)
            self.assertEqual(list(ref[0].items()), list(got[0].items()))
            self.assertEqual(list(ref[1].items()), list(got[1].items()))
            if not ref[1]:
                continue
            recipes = dict(ref[1])
            pool = sorted(bank | set(inputs))
            for v in rng.sample(sorted(recipes), min(len(recipes), 4)):
                if rng.random() < .5:      # slower, cyclic or invalid recipes
                    x = rng.choice(pool)
                    recipes[v] = (x, v ^ x) if rng.random() < .8 else (x, x)
            targets = rng.sample(sorted(ref[0]), min(len(ref[0]), rng.randrange(1, 6)))
            cap = rng.choice([None, 1, 2, 3, 5])
            want = self.emit_ref(recipes, targets, inputs, cap)
            self.assertEqual(want, ds._emit(recipes, targets, inputs, cap))
            self.assertEqual(want, ds._emit(recipes, targets, inputs, cap, ds.WorkClock()))
            kinds["emit" if want is not None else "none"] += 1
        self.assertGreater(min(kinds.values()), 20)


class Configuration(unittest.TestCase):
    def test_registered_with_default_weights(self):
        cfg = settings()
        expect = {"translate": 0.2, "cores": 0.2}
        for name, weight in expect.items():
            self.assertIs(REGISTRY[f"structural.{name}"], MOVES[name])
            self.assertEqual(cfg[f"moves.structural.{name}.weight"], weight)
            self.assertEqual(cfg[f"moves.structural.{name}.burst_weight"], 0.0)

    def test_wide_targets_are_not_applicable(self):
        move = structural.Translate(settings())
        self.assertIsNotNone(move.applicable((65, [3]), None))
        self.assertIsNone(move.applicable((64, [3]), None))

    def test_search_cap(self):
        from xorflux9.core.objective import Objective
        self.assertEqual(structural.search_cap(Objective("gates", 4, None, 2)), 6)
        self.assertIsNone(structural.search_cap(Objective("gates")))
        self.assertIsNone(structural.search_cap(None))


if __name__ == "__main__":
    unittest.main()
