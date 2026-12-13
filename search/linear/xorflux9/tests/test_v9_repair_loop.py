"""Repair-loop breaker (``restart.repair_loop``, v9 opt-in; DESIGN.md section 2).

Constructed scenario over the engine fakes: the worker best is 10@3 (cap 3, soft slack 2).  A
walk move always offers a 9@5 state (fewer gates, too deep), which becomes the chain best and
starts the repair phase; the only repair-family move never repairs.  So every repair expires
and, in v8, the chain reverts to the same 10@3 worker best, finds 9@5 again, and so on forever
(the 2026-10-31 pattern: 3,341 of 3,471 restarts were such reverts).  With the option on, the
first ``repair_loop`` reverts happen as before and later expiries restart through the normal
restart sources (here mostly fresh roots); off, the trajectory is v8's.
"""
import dataclasses
import json
import unittest

from xorflux9.engine import Engine
from xorflux9.moves.base import Proposal
from xorflux9.tests.test_engine_fakes import (FakeConstruct, FakeMove, FakeObjective,
                                              FakePlateau, FakeRecorder, FakeTarget,
                                              fake_factory, make_engine, mk, move_section,
                                              settings_for)

BASE = {"restart.stall_seconds": 0.0, "restart.root_seconds": 0.0,
        "engine.periodic_every": 4, "phase.repair_budget": 6, "phase.burst_budget": 10,
        "scheduler.mode": "fixed", "phase.repair_share": 0.5}


class TrapMove(FakeMove):
    """Offers a 9@5 state (a random variant, so plateau moves change the state)."""

    def propose(self, ctx):
        self.calls += 1
        variant = ctx.rng.randrange(1, 40)
        journal = ctx.state.edit(mk(9, 5, variant))
        return Proposal(self.name, journal, {"components": [self.name]}, 1)


class DeadRepair(FakeMove):
    """A repair-family move that never finds a repair."""

    def propose(self, ctx):
        self.calls += 1
        return None


def build(loop, **over):
    overrides = dict(BASE, **{"restart.repair_loop": loop}, **over)
    settings = settings_for([move_section("trap", 1.0), move_section("fix", 0.0)], overrides)
    moves = [TrapMove(settings, "trap"), DeadRepair(settings, "fix", family="depth")]
    rec = FakeRecorder()
    eng = make_engine(settings, moves, seed=mk(10, 3),
                      objective=FakeObjective(depth_cap=3, soft_depth_slack=2), recorder=rec,
                      construct=FakeConstruct(gates=20, depth=3))
    return eng, rec, settings


def run(eng, steps):
    return [dataclasses.astuple(eng.step()) for _ in range(steps)]


class RepairLoopTest(unittest.TestCase):
    STEPS = 600

    def test_off_reverts_forever(self):
        eng, rec, _ = build(0)
        run(eng, self.STEPS)
        restarts = rec.of("restart")
        self.assertGreater(len(restarts), 20)
        self.assertEqual({r["reason"] for r in restarts}, {"repair_expired"})
        self.assertEqual({r["source"] for r in restarts}, {"best"})
        self.assertEqual(rec.of("repair_loop"), [])
        self.assertNotIn("repair_loops", eng.counters)             # no new counter when off
        self.assertNotIn("repair_loop", eng.checkpoint())          # no new checkpoint key
        self.assertEqual((eng.worker_best_g, eng.worker_best_d), (10, 3))

    def test_on_breaks_the_loop(self):
        n = 3
        off, rec_off, _ = build(0)
        on, rec_on, _ = build(n)
        a, b = run(off, self.STEPS), run(on, self.STEPS)
        loops = rec_on.of("repair_loop")
        self.assertTrue(loops, "the breaker must fire")
        first = loops[0]
        self.assertEqual(first["streak"], n + 1)
        self.assertEqual(first["threshold"], n)
        self.assertEqual(first["target"], {"gates": 10, "depth": 3})
        self.assertGreater(first["proposals"], 0)
        # Identical to the option off until the expiry that triggers it (no other effect).
        reverts_before = [r for r in rec_on.of("restart") if r["reason"] == "repair_expired"]
        self.assertEqual(len(reverts_before), n)                  # then never again (same best)
        cut = next(i for i, (x, y) in enumerate(zip(a, b)) if x != y)
        self.assertEqual(a[:cut], b[:cut])
        self.assertGreater(cut, n * BASE["phase.repair_budget"])  # after n full repairs
        # Later expiries restart through the normal sources: fresh roots appear, and the
        # chain no longer returns to 10@3 by revert.
        restarts = rec_on.of("restart")
        by_reason = {}
        for r in restarts:
            by_reason[r["reason"]] = by_reason.get(r["reason"], 0) + 1
        self.assertEqual(by_reason.get("repair_expired"), n)
        self.assertEqual(by_reason.get("repair_loop"), len(loops))
        self.assertIn("fresh", {r["source"] for r in restarts if r["reason"] == "repair_loop"})
        self.assertEqual(on.counters["repair_loops"], len(loops))
        self.assertEqual(on.restarter.by_reason.get("repair_loop"), len(loops))
        # Off: every expiry reverted to the same circuit.
        self.assertGreater(len(rec_off.of("restart")), 3 * n)

    def test_new_worker_best_starts_a_new_streak(self):
        eng, rec, _ = build(2)
        eng.worker_best_values = frozenset(mk(10, 3))
        self.assertFalse(eng._break_repair_loop())
        self.assertFalse(eng._break_repair_loop())
        self.assertEqual(eng._loop_streak, 2)
        eng.worker_best_values = frozenset(mk(9, 3, 7))           # a new worker best
        self.assertFalse(eng._break_repair_loop())
        self.assertEqual(eng._loop_streak, 1)
        self.assertEqual(rec.of("repair_loop"), [])

    def test_checkpoint_resume_mid_streak(self):
        """The streak is checkpointed: a resume (sorted-key JSON) continues exactly."""
        a, _, settings = build(3)
        b, _, _ = build(3)
        run(a, 40)
        run(b, 40)
        self.assertGreater(b._loop_streak, 0, "resume inside a streak")
        data = json.loads(json.dumps(b.checkpoint(), sort_keys=True))
        self.assertIn("repair_loop", data)
        moves = [TrapMove(settings, "trap"), DeadRepair(settings, "fix", family="depth")]
        b = Engine.resume(data, FakeTarget(), FakeObjective(depth_cap=3, soft_depth_slack=2),
                          settings, recorder=FakeRecorder(), moves=moves,
                          state_factory=fake_factory, construct=FakeConstruct(gates=20, depth=3),
                          plateau_tracker=FakePlateau)
        self.assertEqual(run(a, 400), run(b, 400))
        self.assertEqual(a.counters, b.counters)


if __name__ == "__main__":
    unittest.main()
