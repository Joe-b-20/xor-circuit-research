"""v9, 2026-12-12 (engine.charge_bookkeeping): engine bookkeeping after a kept move is not charged to the move."""
import time
import unittest

from xorflux9.tests.test_engine_fakes import mk
from xorflux9.tests.test_engine_loop import build, script


class BookkeepingNotChargedTest(unittest.TestCase):
    def _charged(self, charge):
        states = [mk(10, 3, v) for v in range(1, 12)]
        over = {"engine.record_stride": 1, "engine.records_per_point": 50,
                "scheduler.cost": "seconds"}
        if charge is not None:
            over["engine.charge_bookkeeping"] = charge
        eng, _, _ = build([("a", 1.0, script(*states))], overrides=over)
        slept = []

        def slow_writer(record):
            time.sleep(0.02)
            slept.append(0.02)
            return {"path": "p"}
        eng.on_record(slow_writer)
        for _ in range(11):
            eng.step()
        self.assertGreaterEqual(len(slept), 10)                 # the records were sampled
        return eng.scheduler.summary()["a"]["work"]

    def test_default_charges_the_move_as_v8(self):
        # Positive control: the default keeps v8's accounting (>= 10 x 20 ms of record I/O).
        self.assertGreater(self._charged(None), 0.15)

    def test_record_sampling_time_is_not_the_moves_cost(self):
        charged = self._charged(False)
        self.assertLess(charged, 0.05, charged)                 # not ~0.2 s of sleeping

if __name__ == "__main__":
    unittest.main()
