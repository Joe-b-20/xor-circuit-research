"""v9 checkpoint invariants (DESIGN.md "Deviations from v8", A1-A4).

v8 was irreproducible around checkpoints in two ways: taking a checkpoint changed the running
engine's trajectory (A1: ``Scheduler.state()`` rescaled its sums in place and dropped the cached
move probabilities), and a resumed engine did not continue like the uninterrupted one (A1: the
cache was lost; A2: the depth-3 annealer's parent order went through sorted-key JSON; also an
expired repair pending its periodic check was not saved).  v9 fixes these.  The invariants,
each checked on the Python and the native backend and across them:

1. *Checkpoint neutrality.*  An engine that takes checkpoints (at many steps, including right
   before and after periodic checks) produces the same ``StepResult`` stream, records and final
   checkpoint digest as one that takes none.
2. *Resume exactness.*  An engine checkpointed after step K, written and read back with the
   real campaign writer (``campaign.checkpoint.save_checkpoint`` / ``load_checkpoint``: JSON
   with sorted keys) and resumed with ``Engine.resume``, continues with the same ``StepResult``
   stream, records and final checkpoint digest as the uninterrupted engine; also when the
   checkpoint is resumed on the other backend.  K is chosen where it matters: the depth-3
   annealer has memory (real cap 3), restarts are frequent, the repair phase is running or has
   just expired, a foundation pin is active.
3. *E0 for runs without checkpoints* is ``test_v9_e0.py``; ``test_e0_default_move_order`` here
   adds a v8-vs-v9 case where v9 builds its move list itself (``load_all()``, canonical order,
   A3) and v8 gets the order of its normal entry path.

Replayable settings only (``scheduler.cost=work``, ``budget.mode=work``, wall-clock restart
timers off, wall-clock structural moves off).  The recorder clock is constant, so the
clock-derived checkpoint fields (ages) are equal too; measured durations (``*_s``,
``seconds``) are left out of the digests.  ``XF9_CKPT_STEPS`` scales the run lengths.
"""
import dataclasses
import json
import os
import random
import tempfile
import unittest
from pathlib import Path

from xorflux9.campaign.checkpoint import digest, load_checkpoint, save_checkpoint
from xorflux9.config.settings import build
from xorflux9.core import native_state
from xorflux9.core.objective import Objective
from xorflux9.core.target import load_target, random_target
from xorflux9.engine import Engine
from xorflux9.telemetry.recorder import NullRecorder
from xorflux9.tests import fixtures

SCALE = float(os.environ.get("XF9_CKPT_STEPS", "1") or 1)

REPLAYABLE = (
    "scheduler.cost=work", "budget.mode=work",
    "restart.stall_seconds=0.0", "restart.root_seconds=0.0",
    *[f"moves.structural.{name}.{knob}=0.0" for name in ("translate", "cores")
      for knob in ("weight", "burst_weight")],
)

BINDING = {"run_id": "test", "worker": "w0"}


def _zero():
    return 0.0


def native_available() -> bool:
    mod, _ = native_state.load(64)
    return mod is not None


def untimed(data):
    """``data`` without measured durations (``*_s``, ``seconds``), recursively."""
    if isinstance(data, dict):
        return {k: untimed(v) for k, v in data.items()
                if not (isinstance(k, str) and (k.endswith("_s") or k == "seconds"))}
    if isinstance(data, (list, tuple)):
        return [untimed(v) for v in data]
    return data


def ckpt_digest(engine) -> str:
    """Digest of the engine's checkpoint without the backend marker and measured durations."""
    data = json.loads(json.dumps(engine.checkpoint()))
    data.pop("backend", None)
    return digest(untimed(data))


@dataclasses.dataclass
class Case:
    label: str
    target: object
    objective: object
    seed: object = None
    rng_seed: int = 1
    extra: tuple = ()
    steps: int = 1200

    def settings(self, backend):
        return build(assignments=(*REPLAYABLE, *self.extra, f"engine.backend={backend}"))


class Run:
    """One engine plus what it produced (step tuples, records)."""

    def __init__(self, engine):
        self.engine = engine
        self.steps = []
        self.records = []
        self.attach()

    def attach(self):
        def save(record):
            self.records.append((record["kind"], record["gate_count"], record["depth"],
                                 tuple(record["values"]), record["it"], record["move"]))
            return {"equivalent": True, "gate_count": record["gate_count"],
                    "depth": record["depth"]}
        self.engine.on_record(save)

    def step(self):
        result = self.engine.step()
        self.steps.append(dataclasses.astuple(result))
        return result


def new_run(case, backend) -> Run:
    settings = case.settings(backend)
    rec = NullRecorder(None, "w0", settings, clock=_zero)
    return Run(Engine(case.target, case.objective, settings, rng_seed=case.rng_seed,
                      recorder=rec, worker_id="w0", seed_circuit=case.seed))


def resume_run(run, case, backend, directory) -> None:
    """Checkpoint ``run.engine`` through the real campaign writer (sorted-key JSON file) and
    replace it by ``Engine.resume`` of what was written, on ``backend``."""
    path = Path(directory) / "checkpoint.json"
    save_checkpoint(path, BINDING, run.engine.checkpoint(), {"counters": {}})
    envelope = load_checkpoint(path, BINDING)
    settings = case.settings(backend)
    rec = NullRecorder(None, "w0", settings, clock=_zero)
    # A worker's recorder continues its id sequences from its sidecar (recorder.json, written
    # by Recorder.checkpoint): improvement ids are part of the lineage the checkpoint holds.
    rec.restore(json.loads(json.dumps(run.engine.recorder.checkpoint(), sort_keys=True)))
    run.engine = Engine.resume(envelope["engine"], case.target, case.objective, settings,
                               recorder=rec)
    run.attach()


# ------------------------------------------------------------------------------- cases
def _joltik():
    return load_target("joltik")


def case_repair():
    # NIST's 44@7 seed is repaired to cap 5 + slack 1; short repair budgets make the repair
    # phase, its expiry and the revert to the worker best frequent.
    target = _joltik()
    return Case("joltik cap 5 repair", target, Objective("gates", depth_cap=5, soft_depth_slack=1),
                seed=fixtures.seeds(target)[0].load(target.n_inputs), rng_seed=3,
                extra=("phase.repair_budget=40", "restart.stall_proposals=400"),
                steps=int(1500 * SCALE))


def case_restarts():
    target = _joltik()
    return Case("joltik cap 4 restarts", target,
                Objective("gates", depth_cap=4, soft_depth_slack=1), rng_seed=5,
                extra=("restart.stall_proposals=120", "restart.w_elite=0.3",
                       "restart.w_best=0.3"), steps=int(1500 * SCALE))


def case_depth3():
    # Real cap 3: depth3.anneal applies and keeps a partition (its parent order is state: the
    # ILS descent re-pairs parents in that order).  Short slices keep the case fast; with v8's
    # sorted-key pairing object a resume here diverges at the first depth3 proposal.
    target = load_target("aes-mixcolumns")
    return Case("mixcolumns cap 3 depth3", target, Objective("gates", depth_cap=3),
                rng_seed=2, extra=("construct.mix.anneal3=0.0",
                                   "moves.depth3.anneal.iterations=300",
                                   "moves.depth3.anneal.ils_batch=2",
                                   "restart.stall_proposals=300"),
                steps=int(400 * SCALE))


def case_foundation():
    target = random_target(10, 10, seed=11)
    return Case("foundation pin", target, Objective("gates", depth_cap=4, soft_depth_slack=1),
                rng_seed=3, extra=("restart.stall_proposals=60", "restart.w_foundation=0.6",
                                   "restart.w_fresh=0.2", "restart.w_best=0.1",
                                   "restart.w_elite=0.1",
                                   "restart.foundation.pin_proposals=150"),
                steps=int(1200 * SCALE))


# ------------------------------------------------------------------------------- tests
class CheckpointExactTest(unittest.TestCase):
    """Invariants 1 and 2 (see the module docstring)."""

    @classmethod
    def setUpClass(cls):
        cls.backends = ["python"] + (["native"] if native_available() else [])
        cls._ref = {}

    def reference(self, case, backend):
        """The uninterrupted run (steps, records, final digest), cached per case/backend."""
        key = (case.label, backend)
        if key not in self._ref:
            run = new_run(case, backend)
            for _ in range(case.steps):
                run.step()
            self._ref[key] = (run.steps, run.records, ckpt_digest(run.engine), run)
        return self._ref[key]

    def compare(self, label, ref, run, start=0):
        steps, records, final, _ = ref
        for i, (a, b) in enumerate(zip(steps[start:], run.steps[start:]), start + 1):
            if a != b:
                self.fail(f"{label}: StepResult differs at step {i}:\n uninterrupted {a}\n"
                          f" checkpointed  {b}")
        self.assertEqual(len(steps), len(run.steps), label)
        self.assertEqual(records, run.records, label + ": records")
        self.assertEqual(final, ckpt_digest(run.engine), label + ": final checkpoint digest")

    # -- 1. checkpoint neutrality -------------------------------------------------------
    def check_neutral(self, case):
        rng = random.Random(case.label)
        at = {1, 2, 63, 64, 65, 127, 128} | {rng.randrange(1, case.steps) for _ in range(40)}
        at |= set(range(5, case.steps, 37))
        for backend in self.backends:
            ref = self.reference(case, backend)
            run = new_run(case, backend)
            run.engine.checkpoint()                       # before the first step, too
            for i in range(1, case.steps + 1):
                run.step()
                if i in at:
                    run.engine.checkpoint()
            self.compare(f"{case.label} [{backend}] neutrality", ref, run)

    def test_neutral_repair(self):
        self.check_neutral(case_repair())

    def test_neutral_restarts(self):
        self.check_neutral(case_restarts())

    def test_neutral_depth3(self):
        self.check_neutral(case_depth3())

    def test_neutral_foundation(self):
        self.check_neutral(case_foundation())

    # -- 2. resume exactness --------------------------------------------------------------
    def check_resume(self, case, when, what, min_step=1, also_at=()):
        """Resume once at the first step >= ``min_step`` where ``when(engine)`` holds (and
        at each of ``also_at``), for every backend pair; compare with the uninterrupted run
        of the source backend."""
        hits = 0
        for src in self.backends:
            for dst in self.backends:
                ref = self.reference(case, src)
                run = new_run(case, src)
                fired = False
                with tempfile.TemporaryDirectory() as tmp:
                    for i in range(1, case.steps + 1):
                        run.step()
                        due = i in also_at
                        if not fired and i >= min_step and when(run.engine):
                            fired = due = True
                        if due:
                            resume_run(run, case, dst, tmp)
                            self.assertEqual(native_state.is_native(run.engine.state),
                                             dst == "native")
                hits += fired
                self.compare(f"{case.label} [{src} -> {dst}] resume ({what})", ref, run)
        self.assertGreater(hits, 0, f"{case.label}: never reached a point where {what}")

    def test_resume_repair_phase(self):
        self.check_resume(case_repair(), lambda e: e.phase.phase == "repair",
                          "repair phase running", min_step=10, also_at=(700,))

    def test_resume_repair_expired_pending(self):
        # between a repair's expiry and the periodic check that reverts the chain
        self.check_resume(case_repair(), lambda e: e._repair_expired, "expired repair pending")

    def test_resume_restarts(self):
        case = case_restarts()
        self.check_resume(case, lambda e: e.counters["restarts"] >= 3, "after 3 restarts",
                          also_at=(129, 999))
        self.assertGreaterEqual(self.reference(case, "python")[3].engine.counters["restarts"], 5)

    def test_resume_depth3_memory(self):
        case = case_depth3()
        idx = None

        def when(engine):
            nonlocal idx
            if idx is None:
                names = [m.name for m in engine._moves]
                self.assertIn("depth3.anneal", names)
                idx = names.index("depth3.anneal")
            return engine.scheduler.pulls[idx] >= 3
        self.check_resume(case, when, "depth3 annealer has memory", also_at=(200, 333))

    def test_resume_foundation_pin(self):
        self.check_resume(case_foundation(), lambda e: e._pin is not None,
                          "foundation pin active", min_step=100)

    def test_depth3_pairing_order_survives_sorted_json(self):
        """A2 directly: the encoded partition keeps its parent order through sorted-key JSON
        (v8's ``{str(parent): pairs}`` lost it); the v8 object form still loads."""
        from xorflux9.moves import depth3
        from xorflux9.config.settings import build as build_settings
        target = load_target("aes-mixcolumns")
        model = depth3.Depth3Model(target.n_inputs, list(target.rows), True)
        part = depth3.Partition(model)
        rng = random.Random(4)
        part.restore(None, rng)
        for _ in range(200):                         # reshuffle the parent order
            part.repair(rng.choice(list(part.big)), rng)
            o = rng.randrange(len(model.T))
            part.set_choice(o, rng.randrange(len(model.splits[o])), rng)
        snap = part.snapshot()
        order = list(snap[1])
        self.assertNotEqual(order, sorted(order, key=str), "order must be non-trivial")
        text = json.dumps(depth3._encode_snap(model, snap), sort_keys=True)
        back = depth3._decode_snap(model, json.loads(text))
        self.assertEqual(list(back[1]), order)
        restored = depth3.Partition(model)
        restored.restore(back, random.Random(0))
        self.assertEqual(list(restored.big), list(part.big))
        old = {"choices": json.loads(text)["choices"],
               "pairing": {str(m): list(pr) for m, pr in snap[1].items()}}
        self.assertEqual(depth3._decode_snap(model, old)[1], back[1])     # same pairs
        build_settings()                                                  # (schema loads)

    def test_old_scheduler_state_loads(self):
        """A v8 scheduler state (no ``exact``) still loads, with v8's behaviour (normalised
        sums, scale 1, cache dropped)."""
        from xorflux9.engine.scheduler import Scheduler
        cfg = build().view("scheduler")
        priors = {"plateau": [1.0, 2.0], "burst": [1.0, 1.0], "repair": [1.0, 0.0]}
        a = Scheduler(cfg, ["x", "y"], priors)
        rng = random.Random(1)
        for i in range(300):
            idx = a.pick("plateau", rng)
            a.credit(idx, 1 + i % 5, i % 3 == 0, i % 50 == 0, False, False)
        state = json.loads(json.dumps(a.state(), sort_keys=True))
        exact = state.pop("exact")
        b = Scheduler(cfg, ["x", "y"], priors)
        b.load_state(state)
        self.assertEqual(b.scale, 1.0)
        self.assertEqual(b._cum, {})
        self.assertEqual(b.R, state["R"])
        c = Scheduler(cfg, ["x", "y"], priors)
        c.load_state({**state, "exact": exact})
        self.assertEqual((c.R, c.N, c.W, c.scale, c._cum), (a.R, a.N, a.W, a.scale, a._cum))


class E0DefaultOrderTest(unittest.TestCase):
    """Invariant 3 with v9's own move list (A3): v9 builds its moves with ``load_all()``
    (canonical order); v8 gets the order its normal entry path produces (``load_all()`` in a
    fresh process: walk, lns, depth, structural, depth3).  Neither side checkpoints."""

    def test_e0_default_move_order(self):
        from xorflux9.moves.base import CANONICAL_ORDER, load_all
        from xorflux9.tests import test_v9_e0 as e0
        v8_registry = e0.V8["load_all"]()
        self.assertEqual(sorted(v8_registry), sorted(CANONICAL_ORDER))
        self.assertEqual(list(load_all()), list(CANONICAL_ORDER))
        settings8 = e0.V8["build"](assignments=list(e0.DETERMINISTIC))
        settings9 = e0.V9["build"](assignments=[*e0.DETERMINISTIC, "engine.backend=python"])
        target8, target9 = e0.V8["load_map"]("joltik"), e0.V9["load_map"]("joltik")
        with open(target8.seeds[0].path) as fh:
            seed = json.load(fh)
        a = e0.V8["Engine"](target8, e0.V8["Objective"]("gates", depth_cap=5), settings8,
                            rng_seed=1, recorder=e0.V8["NullRecorder"](None, "w0", settings8),
                            worker_id="w0", seed_circuit=seed,
                            moves=[v8_registry[n](settings8) for n in CANONICAL_ORDER])
        b = e0.V9["Engine"](target9, e0.V9["Objective"]("gates", depth_cap=5), settings9,
                            rng_seed=1, recorder=e0.V9["NullRecorder"](None, "w0", settings9),
                            worker_id="w0", seed_circuit=seed)
        self.assertEqual([m.name for m in a._moves], [m.name for m in b._moves])
        for i in range(int(1500 * SCALE)):
            ra, rb = dataclasses.astuple(a.step()), dataclasses.astuple(b.step())
            if ra != rb:
                self.fail(f"StepResult differs at step {i + 1}: {ra} != {rb}")
        self.assertEqual(a.state.key(), b.state.key())
        self.assertEqual(a.rng.getstate(), b.rng.getstate())

    def test_load_all_ignores_import_order(self):
        """``load_all()`` returns the canonical order whatever registered first."""
        from xorflux9.moves import base
        saved = dict(base.REGISTRY)
        try:
            shuffled = list(saved.items())
            random.Random(2).shuffle(shuffled)
            base.REGISTRY.clear()
            base.REGISTRY.update(shuffled)
            names = list(base.load_all())
            self.assertEqual(names[:len(base.CANONICAL_ORDER)], list(base.CANONICAL_ORDER))
        finally:
            base.REGISTRY.clear()
            base.REGISTRY.update(saved)


if __name__ == "__main__":
    unittest.main()
