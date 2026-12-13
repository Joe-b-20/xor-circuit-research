"""``engine.skip_futile`` (v9, opt-in): a scheduler pick of a move whose cheap precondition
says the proposal is a certain no-op (``Move.futile_gate``; depth.repair's ``no_goal`` and
``goal_below_popcount_bound``) is replaced by a draw among the other moves.

* gate unit test: DepthRepair.futile_gate matches propose()'s no-op reasons;
* off (default): identical to an engine built without the knob (no counter, no change);
* on at a cap equal to the popcount bound: depth.repair is never proposed, the skips are counted,
  and two runs with the same seed are identical (replayable);
* positive control: on at a cap above the bound, depth.repair still runs (squeeze is not futile).
"""
import random
import unittest

from xorflux9.config.settings import build
from xorflux9.core.budget import Budget
from xorflux9.core.objective import Objective
from xorflux9.core.target import min_depth, random_target
from xorflux9.core.valueset import ValueSet
from xorflux9.engine import Engine
from xorflux9.moves.base import MoveContext
from xorflux9.moves.construct import build_root
from xorflux9.moves.depth import DepthRepair
from xorflux9.telemetry.recorder import NullRecorder

TARGET = random_target(8, 8, seed=3)
BOUND = min_depth(TARGET.rows)


class Counting(NullRecorder):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.moves = []

    def proposal(self, fields):
        self.moves.append((fields["move"], fields["gates"], fields["depth"]))


def run(cap, steps=300, assignments=(), seed=7):
    settings = build(assignments=("restart.stall_seconds=0.0", "restart.root_seconds=0.0",
                                  "restart.stall_proposals=150", "engine.backend='python'",
                                  "scheduler.cost='work'", "budget.mode='work'",
                                  # structural moves are wall-clock bounded: off for replay
                                  "moves.structural.translate.weight=0",
                                  "moves.structural.translate.burst_weight=0",
                                  "moves.structural.cores.weight=0",
                                  "moves.structural.cores.burst_weight=0",
                                  *assignments))
    obj = Objective("gates", depth_cap=cap, soft_depth_slack=0)
    recorder = Counting(None, "w0", settings)
    engine = Engine(TARGET, obj, settings, rng_seed=seed, recorder=recorder, worker_id="w0")
    for _ in range(steps):
        engine.step()
    return engine, recorder.moves


class GateTest(unittest.TestCase):
    def test_gate_matches_propose(self):
        """futile(depth) is True exactly when propose() returns no_goal or the bound reason."""
        settings = build()
        r = random.Random(1)
        for i in range(40):
            t = random_target(6, 6, seed=i)
            values = build_root('paar', t, random.Random(i))[0]
            vs = ValueSet(t.n_inputs, t.rows, values, cap=None)
            vs.trim()
            if not vs.ok():
                continue
            d = vs.depth()
            for cap in (None, max(0, d - 1), d, d + 1, min_depth(t.rows)):
                for squeeze in (True, False):
                    s = build(assignments=(f"moves.depth.repair.squeeze={str(squeeze).lower()}",))
                    mv = DepthRepair(s)
                    obj = Objective("gates", depth_cap=cap)
                    gate = mv.futile_gate(t, obj)
                    ctx = MoveContext(state=vs, target=t, objective=obj, best_key=(),
                                      rng=random.Random(r.random()), cfg=mv.cfg,
                                      budget=Budget(10 ** 6), settings=settings)
                    key = vs.key()
                    prop = mv.propose(ctx)
                    reason = prop.trace.get("reason")
                    if prop.journal is not None:
                        vs.rollback(prop.journal)
                    self.assertEqual(vs.key(), key)
                    self.assertEqual(gate(d), reason in ("no_goal", "goal_below_popcount_bound"),
                                     (i, cap, squeeze, d, reason))


class EngineTest(unittest.TestCase):
    def test_off_is_v8(self):
        a, ma = run(BOUND)
        b, mb = run(BOUND, assignments=("engine.skip_futile=false",))
        self.assertEqual(ma, mb)
        self.assertNotIn("futile_skips", a.counters)
        self.assertIn("depth.repair", {m for m, _, _ in ma})

    def test_on_at_the_bound_skips_and_replays(self):
        a, ma = run(BOUND, assignments=("engine.skip_futile=true",))
        b, mb = run(BOUND, assignments=("engine.skip_futile=true",))
        self.assertEqual(ma, mb)
        self.assertEqual(a.state.key(), b.state.key())
        self.assertNotIn("depth.repair", {m for m, _, _ in ma})
        self.assertGreater(a.counters["futile_skips"], 0)
        self.assertEqual(len(ma), 300)          # skips are not proposals

    def test_positive_control_above_the_bound(self):
        a, ma = run(BOUND + 2, assignments=("engine.skip_futile=true",))
        used = [d for m, _, d in ma if m == "depth.repair"]
        self.assertTrue(used, "squeeze above the popcount bound is not futile")


if __name__ == "__main__":
    unittest.main()
