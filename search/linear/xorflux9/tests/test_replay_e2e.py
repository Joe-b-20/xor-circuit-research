"""Dossier replay end to end on both kernels (native and python).

A real engine (registered moves, constructors, NullRecorder) runs on one backend; every
improvement dossier with a replay seed is read back as JSON and replayed with
``engine.replay.replay_dossier`` on the native AND on the python backend, and must reproduce
the recorded after-state.  Cap 3 brings in ``depth3.anneal``, whose memory a proposal changes
irreversibly: its dossiers carry the memory snapshotted *before* the proposal
(``replay.move_state_when = "before"``, ``engine.dossier.SNAPSHOT_BEFORE``); the positive control
checks such a dossier exists and replays.  (Before the pre-proposal snapshot, 2 of 2 depth3
dossiers of a 10-minute MixColumns cap-3 run failed to replay from the post-proposal memory: the
ILS stage kept improving the seed's best after the proposal.)
"""
import json
import unittest

try:
    from xorflux9.config.settings import build
    from xorflux9.core.native_state import load
    from xorflux9.core.objective import Objective
    from xorflux9.core.target import random_target
    from xorflux9.engine import Engine
    from xorflux9.engine.replay import replay_dossier
    from xorflux9.telemetry.recorder import NullRecorder
    MISSING = None
    NATIVE = load(8)[0] is not None
except Exception as exc:          # noqa: BLE001 - any import failure means "not built yet"
    MISSING = repr(exc)
    NATIVE = False

BASE = ("restart.stall_seconds=0.0", "restart.root_seconds=0.0", "restart.stall_proposals=400",
        "scheduler.cost=work", "budget.mode=work",
        # structural moves run under wall-clock budgets (replayable "no"): leave them out
        "moves.structural.translate.weight=0.0", "moves.structural.translate.burst_weight=0.0",
        "moves.structural.cores.weight=0.0", "moves.structural.cores.burst_weight=0.0")


def settings_for(backend, extra=()):
    return build(assignments=(*BASE, f"engine.backend={backend}", *extra))


@unittest.skipIf(MISSING, f"stack not importable: {MISSING}")
class ReplayEndToEndTest(unittest.TestCase):
    def run_engine(self, backend, cap, steps, extra=(), target=None):
        settings = settings_for(backend, extra)
        target = target or random_target(8, 8, seed=3)
        obj = Objective("gates", depth_cap=cap)
        recorder = NullRecorder(None, "w0", settings)
        engine = Engine(target, obj, settings, rng_seed=11, recorder=recorder, worker_id="w0")
        for _ in range(steps):
            engine.step()
        dossiers = [json.loads(json.dumps(d)) for d in recorder.dossiers.values()]
        return dossiers, target, obj, extra

    def check_replays(self, dossiers, target, obj, extra):
        replayed = 0
        for d in dossiers:
            if (d.get("replay") or {}).get("replayable") in (None, "no"):
                continue
            for backend in (("native", "python") if NATIVE else ("python",)):
                out = replay_dossier(d, target, obj, settings_for(backend, extra))
                self.assertTrue(out["match"], (backend, d["id"], d["move"],
                                               d["trace"].get("components"), out.get("reason"),
                                               out.get("symdiff")))
            replayed += 1
        self.assertTrue(replayed, "no replayable dossier")
        return replayed

    @unittest.skipUnless(NATIVE, "native kernel unavailable")
    def test_native_run_replays_on_both_backends(self):
        dossiers, target, obj, extra = self.run_engine("native", None, 1500)
        self.check_replays(dossiers, target, obj, extra)

    def test_python_run_replays_on_both_backends(self):
        dossiers, target, obj, extra = self.run_engine("python", None, 600)
        self.check_replays(dossiers, target, obj, extra)

    def test_depth3_dossiers_replay_from_the_pre_proposal_memory(self):
        backend = "native" if NATIVE else "python"
        # depth3.anneal alone (walk moves would win every race) on a 16x16 target where it
        # improves after its first call (8x8 targets are solved by the first call)
        extra = ("moves.depth3.anneal.iterations=100", "moves.depth3.anneal.ils_batch=2",
                 "moves.walk.remove1.weight=0.0", "moves.walk.remove1.burst_weight=0.0",
                 "moves.walk.expand.weight=0.0", "moves.walk.expand.burst_weight=0.0",
                 "moves.lns.rebuild.weight=0.0", "moves.lns.rebuild.burst_weight=0.0")
        dossiers, target, obj, extra = self.run_engine(
            backend, 3, 80, extra, random_target(16, 16, density=0.3, seed=3))
        d3 = [d for d in dossiers if d["move"] == "depth3.anneal"
              and d["replay"].get("move_calls")]
        self.assertTrue(d3, "positive control: a depth3 improvement after its first call")
        for d in d3:
            self.assertEqual(d["replay"].get("move_state_when"), "before")
            self.assertEqual(d["replay"]["replayable"], "move_state")
        self.check_replays(dossiers, target, obj, extra)


if __name__ == "__main__":
    unittest.main()
