"""The ``v9`` profile and the counted search timers (DESIGN.md section 6.1).

* the profile loads, switches the seconds timers off and the counted ones on;
* the timers fire at the expected proposal counts (stall, incumbent stall, root age; flat in
  circuit size with ``proposals_size_exponent = 0``; v8's size law with the default null);
* ``scheduler.half_life_proposals`` halves credit every that many proposals, whatever each
  proposal cost;
* an engine with the profile's timers (scaled down so they fire in a short test) replays
  exactly in work mode, twice on the Python backend and on the native one.
"""
import dataclasses
import unittest

from xorflux9.config.settings import build
from xorflux9.core import native_state
from xorflux9.core.objective import Objective
from xorflux9.core.target import load_target
from xorflux9.engine import Engine
from xorflux9.engine.restart import RestartController
from xorflux9.engine.scheduler import Scheduler
from xorflux9.telemetry.recorder import NullRecorder

FAR = 1e12          # a clock reading at which every seconds timer would have fired


class ProfileTest(unittest.TestCase):
    def test_profile_values(self):
        s = build(["default", "v9"])
        self.assertEqual(s["restart.stall_seconds"], 0.0)
        self.assertEqual(s["restart.root_seconds"], 0.0)
        self.assertEqual(s["restart.stall_proposals"], 1_500_000)
        self.assertEqual(s["restart.root_proposals"], 6_000_000)
        self.assertEqual(s["restart.proposals_size_exponent"], 0.0)
        self.assertEqual(s["scheduler.half_life_proposals"], 1_000_000)
        # The rest of the search is untouched.
        changed = set(s.non_default())
        self.assertEqual(changed, {"restart.stall_seconds", "restart.root_seconds",
                                   "restart.stall_proposals", "restart.root_proposals",
                                   "restart.proposals_size_exponent",
                                   "scheduler.half_life_proposals"})

    def test_defaults_are_v8(self):
        s = build(["default"])
        self.assertEqual(s["restart.root_proposals"], 0)
        self.assertIsNone(s["restart.proposals_size_exponent"])
        self.assertEqual(s["scheduler.half_life_proposals"], 0)
        self.assertEqual(s["restart.repair_loop"], 0)


class TimerTest(unittest.TestCase):
    def controller(self, *profiles, **over):
        s = build(["default", *profiles],
                  assignments=[f"restart.{k}={v}" for k, v in over.items()])
        rc = RestartController(s.view("restart"))
        rc.started(0, 0, 0.0)
        return rc

    def test_stall_fires_at_the_proposal_count_flat_in_size(self):
        rc = self.controller("v9")
        for gates in (30, 100, 540):
            self.assertIsNone(rc.due(1_499_999, 0, FAR, gates, incumbent=False))
            self.assertEqual(rc.due(1_500_000, 0, FAR, gates, incumbent=False),
                             "stall_proposals", gates)
            # A chain holding the worker best gets incumbent_factor (2) times as long and is
            # exempt from the root budget.
            self.assertIsNone(rc.due(2_999_999, 0, FAR, gates, incumbent=True))
            self.assertEqual(rc.due(3_000_000, 0, FAR, gates, incumbent=True),
                             "stall_proposals")
            self.assertEqual(rc.limits(gates, False),
                             {"stall_proposals": 1.5e6, "root_proposals": 6e6})

    def test_root_proposals(self):
        rc = self.controller("v9")
        rc.improved(5_000_000, 0, 0.0)          # the chain keeps improving: no stall
        self.assertIsNone(rc.due(5_999_999, 0, FAR, 200, incumbent=False))
        self.assertEqual(rc.due(6_000_000, 0, FAR, 200, incumbent=False), "root_proposals")
        self.assertIsNone(rc.due(6_000_000, 0, FAR, 200, incumbent=True))

    def test_default_size_law_applies_to_counted_timers(self):
        # null proposals_size_exponent: v8's law (size_exponent 1 above size_ref 100)
        rc = self.controller(stall_proposals=1000, root_proposals=4000)
        self.assertIsNone(rc.due(1999, 0, 0.0, 200, incumbent=False))
        self.assertEqual(rc.due(2000, 0, 0.0, 200, incumbent=False), "stall_proposals")
        rc = self.controller(stall_proposals=1000, proposals_size_exponent=0.5)
        self.assertEqual(rc.due(2000, 0, 0.0, 400, incumbent=False), "stall_proposals")
        self.assertIsNone(rc.due(1999, 0, 0.0, 400, incumbent=False))


class HalfLifeTest(unittest.TestCase):
    def test_half_life_counts_proposals(self):
        cfg = build(["default", "v9"],
                    assignments=["scheduler.half_life_proposals=100"]).view("scheduler")
        priors = {"plateau": [1.0, 1.0], "burst": [1.0, 1.0], "repair": [1.0, 1.0]}
        s = Scheduler(cfg, ["a", "b"], priors)
        s.credit(0, 0.37, False, True, False, False)          # one reward, then 100 proposals
        r0 = s.R[0] / s.scale
        for i in range(100):
            s.credit(1, 0.001 + i * 0.05, False, False, False, False)   # any cost
        self.assertAlmostEqual(s.R[0] / s.scale, r0 / 2, places=12)
        # cost-unit half-life (v8): the same 100 proposals discount by their cost instead
        cfg8 = build(["default"], assignments=["scheduler.half_life=100.0"]).view("scheduler")
        t = Scheduler(cfg8, ["a", "b"], priors)
        t.credit(0, 0.37, False, True, False, False)
        q0 = t.R[0] / t.scale
        cost = sum(0.001 + i * 0.05 for i in range(100))
        for i in range(100):
            t.credit(1, 0.001 + i * 0.05, False, False, False, False)
        self.assertAlmostEqual(t.R[0] / t.scale, q0 * 0.5 ** (cost / 100), places=9)


class ReplayTest(unittest.TestCase):
    """The profile's counted timers keep a run replayable (work mode), on both backends."""

    SCALED = ("restart.stall_proposals=150", "restart.root_proposals=500",
              "scheduler.half_life_proposals=2000", "scheduler.cost=work", "budget.mode=work",
              "restart.w_elite=0.3", "restart.w_best=0.2",
              *[f"moves.structural.{n}.{k}=0.0" for n in ("translate", "cores")
                for k in ("weight", "burst_weight")])

    def run_engine(self, backend, steps=700):
        settings = build(["default", "v9"], assignments=(*self.SCALED,
                                                          f"engine.backend={backend}"))
        target = load_target("joltik")
        rec = NullRecorder(None, "w0", settings, clock=lambda: 0.0)
        eng = Engine(target, Objective("gates", depth_cap=4, soft_depth_slack=1), settings,
                     rng_seed=11, recorder=rec, worker_id="w0")
        return [dataclasses.astuple(eng.step()) for _ in range(steps)], eng

    def test_replay_both_backends(self):
        a, ea = self.run_engine("python")
        b, _ = self.run_engine("python")
        self.assertEqual(a, b)
        reasons = ea.restarter.by_reason
        self.assertGreater(reasons.get("stall_proposals", 0), 0, reasons)
        self.assertTrue(ea.scheduler.per_proposal)
        if native_state.load(64)[0] is None:
            self.skipTest("native kernel unavailable")
        c, ec = self.run_engine("native")
        self.assertTrue(native_state.is_native(ec.state))
        self.assertEqual(a, c)
        self.assertEqual(ea.restarter.by_reason, ec.restarter.by_reason)


if __name__ == "__main__":
    unittest.main()
