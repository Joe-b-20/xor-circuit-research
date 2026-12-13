"""v9, 2026-12-12: engine.fresh_repair_clears_expiry (stale repair expiry reverted a fresh repair)."""
import unittest

from xorflux9.engine.phase import REPAIR
from xorflux9.tests.test_engine_fakes import FakeObjective, FakeRecorder, NoopMove, mk
from xorflux9.tests.test_engine_loop import build, script


def _repair_engine(fix: bool):
    """g: 9@5 (beats 10@3 but too deep: repair, budget 5); d: never proposes.  The first
    repair runs out at it 5; at it 6 g makes 8@5, a better infeasible chain best that opens a
    fresh repair; the periodic check (every 8) comes at it 8."""
    rec = FakeRecorder()
    specs = [("g", 1.0, script(mk(9, 5, 1), mk(8, 5, 2))),
             ("d", 0.0, lambda s, n: NoopMove(s, n, family="depth"))]
    over = {"scheduler.mode": "fixed", "phase.repair_share": 1.0, "phase.repair_budget": 5,
            "engine.periodic_every": 8}
    if fix:
        over["engine.fresh_repair_clears_expiry"] = True
    eng, _, _ = build(specs, recorder=rec, overrides=over,
                      objective=FakeObjective(depth_cap=3, soft_depth_slack=2))
    return eng, rec


class StaleRepairExpiryTest(unittest.TestCase):
    def test_default_keeps_v8_stale_revert(self):
        # Positive control: the bug as v8 has it (the default must keep it).
        eng, rec = _repair_engine(False)
        for _ in range(8):
            eng.step()
        self.assertEqual([e["reason"] for e in rec.of("restart")], ["repair_expired"])
        self.assertEqual(eng.snapshot()["cur"], [10, 3])        # back on the worker best

    def test_fresh_repair_clears_pending_expiry(self):
        eng, rec = _repair_engine(True)
        for i in range(1, 9):
            eng.step()
            if i == 6:
                self.assertEqual(eng.phase.phase, REPAIR)
                self.assertFalse(eng._repair_expired)
        self.assertEqual(rec.of("restart"), [])
        self.assertEqual(eng.phase.phase, REPAIR)               # the 8@5 repair goes on
        self.assertEqual(eng.snapshot()["chain_best"], [8, 5])
        for _ in range(8):                                      # its own budget runs out
            eng.step()
        self.assertEqual([e["reason"] for e in rec.of("restart")], ["repair_expired"])

if __name__ == "__main__":
    unittest.main()
