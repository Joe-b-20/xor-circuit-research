"""``engine.seed_repair_rounds`` (v9, opt-in): a failed seed repair is called again from the
shallowest state reached, up to this many calls.

The first ``repair_to`` call is forced to fail (mock) so the test does not depend on how hard
the seed is: with 1 round (default, v8) the seed is rejected and a fresh root replaces it; with
2 rounds the second call repairs it (positive control), and the event says so.
"""
import random
import unittest
from unittest import mock

from xorflux9.config.settings import build
from xorflux9.core.objective import Objective
from xorflux9.core.target import min_depth, random_target
from xorflux9.core.valueset import ValueSet
from xorflux9.engine import Engine
from xorflux9.moves.construct import build_root
from xorflux9.moves.depth import DepthRepair
from xorflux9.telemetry.recorder import NullRecorder


class Events(NullRecorder):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.evlog = []

    def event(self, ev, **fields):
        self.evlog.append((ev, fields))
        return super().event(ev, **fields)


def deep_seed():
    for s in range(50):
        t = random_target(8, 8, seed=s)
        values = build_root('paar', t, random.Random(s))[0]
        vs = ValueSet(t.n_inputs, t.rows, values, cap=None)
        vs.trim()
        if vs.ok() and vs.depth() > min_depth(t.rows) + 1:
            return t, sorted(vs.key()), vs.depth()
    raise AssertionError("no deep seed")


class SeedRepairRounds(unittest.TestCase):
    def start(self, rounds, fail_first):
        target, values, depth = deep_seed()
        settings = build(assignments=("engine.backend='python'",
                                      f"engine.seed_repair_rounds={rounds}"))
        obj = Objective("gates", depth_cap=depth - 1, soft_depth_slack=0)
        recorder = Events(None, "w0", settings)
        real = DepthRepair.repair_to
        calls = []

        def flaky(self_, state, goal, rng, budget, tries):
            calls.append(goal)
            if fail_first and len(calls) == 1:
                return False                    # as if every bank failed at the first level
            return real(self_, state, goal, rng, budget, tries)
        with mock.patch.object(DepthRepair, "repair_to", flaky):
            engine = Engine(target, obj, settings, rng_seed=3, recorder=recorder,
                            worker_id="w0", seed_circuit=values)
        evs = {ev: f for ev, f in recorder.evlog}
        return engine, calls, evs

    def test_default_single_call(self):
        engine, calls, evs = self.start(1, True)
        self.assertEqual(len(calls), 1)
        self.assertEqual(engine.source, "fresh")
        self.assertIn("seed_repair_failed", evs)
        self.assertNotIn("rounds", evs["seed_repair_failed"])

    def test_second_round_repairs(self):
        engine, calls, evs = self.start(2, True)
        self.assertEqual(len(calls), 2)
        self.assertEqual(engine.source, "seed")
        self.assertTrue(engine.root.get("repaired"))
        self.assertEqual(evs["seed_repaired"]["rounds"], 2)
        self.assertLessEqual(engine.cur_d, engine.objective.search_cap)

    def test_no_extra_round_after_success(self):
        engine, calls, evs = self.start(4, False)
        self.assertEqual(len(calls), 1)
        self.assertEqual(evs["seed_repaired"]["rounds"], 1)


if __name__ == "__main__":
    unittest.main()
