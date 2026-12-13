"""Contract E3: the engine on the native kernel runs exactly like the engine on the Python one.

Two engines with the same settings, target, seed and RNG seed, one with
``engine.backend=python`` and one with ``engine.backend=native``, must produce identical
StepResult streams, chain states (``state.key()``) after every step, engine RNG states and
checkpoints (apart from the checkpoint's ``backend`` marker).  Replayable settings only:
``scheduler.cost=work``, ``budget.mode=work``, wall-clock restart timers off (restarts are
forced by a tiny ``restart.stall_proposals`` instead) and the structural moves (wall-clock
budgets) off.  Cases: random maps and real ones (joltik, fox-mu4, aes-invmixcolumns with the
88@19 seed, deeper than the cap, so the seed repair runs), with and without foundation
restarts (the level-1 restriction).  On the native backend every move without a native body
runs through the bridge, so this also checks that no move depends on the iteration order of
the state's dicts and sets.

``XF9_E3_STEPS`` sets the steps per case (default 400).  Skipped when the native module
cannot be built or loaded.
"""
import json
import os
import unittest

from xorflux9.config.settings import build
from xorflux9.core import native_state
from xorflux9.core.objective import Objective
from xorflux9.core.target import load_target, random_target
from xorflux9.engine import Engine
from xorflux9.telemetry.recorder import NullRecorder
from xorflux9.tests import fixtures

STEPS = int(os.environ.get('XF9_E3_STEPS', '400') or 400)

REPLAYABLE = (
    "scheduler.cost=work", "budget.mode=work",
    "restart.stall_seconds=0.0", "restart.root_seconds=0.0",
    *[f"moves.structural.{name}.{knob}=0.0" for name in ("translate", "cores")
      for knob in ("weight", "burst_weight")],
)


class Recorder(NullRecorder):
    """NullRecorder that keeps the events (minus wall-clock fields) for comparison."""

    def __init__(self, settings):
        super().__init__(None, "w0", settings)
        self.kept = []

    def event(self, ev, **fields):
        if ev != "backend":
            self.kept.append((ev, strip_times(fields)))
        return super().event(ev, **fields)


def _wall_clock(key):
    return key in ("seconds", "t", "elapsed", "wall") or key.endswith(("_s", "_t", "_seconds"))


def strip_times(obj):
    """``obj`` without wall-clock fields (ages, timestamps, measured seconds)."""
    if isinstance(obj, dict):
        return {k: strip_times(v) for k, v in obj.items() if not _wall_clock(str(k))}
    if isinstance(obj, (list, tuple)):
        return [strip_times(v) for v in obj]
    return obj


def clean_checkpoint(data):
    data = strip_times(json.loads(json.dumps(data)))
    data.pop("backend", None)
    return data


def make(backend, target, objective, assignments, seed, rng_seed):
    settings = build(assignments=(*REPLAYABLE, *assignments, f"engine.backend={backend}"))
    rec = Recorder(settings)
    engine = Engine(target, objective, settings, rng_seed=rng_seed, recorder=rec,
                    worker_id="w0", seed_circuit=seed)
    engine.on_record(lambda record: {"equivalent": True, "gate_count": record["gate_count"],
                                     "depth": record["depth"]})
    return engine, rec, settings


class NativeEngineTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        mod, why = native_state.load(64)
        if mod is None:
            raise unittest.SkipTest('native kernel unavailable: %s' % why)
        if os.environ.get('XORFLUX9_BACKEND'):
            # the knob is explicit in these tests; the variable only overrides auto
            pass

    def run_pair(self, label, target, objective, assignments=(), seed=None, steps=STEPS,
                 rng_seed=7, resume_at=None):
        a, ra, settings = make("python", target, objective, assignments, seed, rng_seed)
        b, rb, _ = make("native", target, objective, assignments, seed, rng_seed)
        self.assertFalse(native_state.is_native(a.state), label)
        self.assertTrue(native_state.is_native(b.state), label)
        self.assertEqual(a.state.key(), b.state.key(), label + ': initial state')
        self.assertEqual(clean_checkpoint(a.checkpoint()), clean_checkpoint(b.checkpoint()),
                         label + ': initial checkpoint')
        for i in range(steps):
            sa = a.step()
            sb = b.step()
            if sa != sb or a.state.key() != b.state.key():
                self.fail('%s: step %d differs:\n python %r\n native %r\n key diff +%s -%s'
                          % (label, i + 1, sa, sb, sorted(b.state.key() - a.state.key())[:6],
                             sorted(a.state.key() - b.state.key())[:6]))
            if resume_at is not None and i + 1 == resume_at:
                # resume the native engine from the Python engine's checkpoint (and the
                # other way round): the kernels are interchangeable at a checkpoint
                da = json.loads(json.dumps(a.checkpoint()))
                db = json.loads(json.dumps(b.checkpoint()))
                self.assertEqual(db.pop("backend", None), "native")
                self.assertNotIn("backend", da)
                b = Engine.resume(da, target, objective, b.settings, recorder=Recorder(b.settings))
                a = Engine.resume(db, target, objective, a.settings, recorder=Recorder(a.settings))
                self.assertTrue(native_state.is_native(b.state))
                self.assertFalse(native_state.is_native(a.state))
        self.assertEqual(a.rng.getstate(), b.rng.getstate(), label + ': engine rng')
        self.assertEqual(clean_checkpoint(a.checkpoint()), clean_checkpoint(b.checkpoint()),
                         label + ': final checkpoint')
        if resume_at is None:
            self.assertEqual(ra.kept, rb.kept, label + ': events')
        return a, b

    def test_random_maps(self):
        for i, (n, m, cap) in enumerate(((8, 8, None), (8, 8, 4), (10, 10, 4), (12, 9, 5))):
            target = random_target(n, m, seed=3 + i)
            obj = Objective("gates", depth_cap=cap, soft_depth_slack=2 if cap else 0)
            self.run_pair('random %dx%d cap %s' % (n, m, cap), target, obj,
                          ("restart.stall_proposals=120", "debug.check_every=50"),
                          rng_seed=7 + i)

    def test_joltik_with_restarts(self):
        target = load_target('joltik')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective("gates", depth_cap=4, soft_depth_slack=1)
        self.run_pair('joltik cap 4', target, obj, ("restart.stall_proposals=80",),
                      seed=seed, resume_at=STEPS // 2)

    def test_foundation_restarts(self):
        target = random_target(10, 10, seed=11)
        obj = Objective("gates", depth_cap=4, soft_depth_slack=1)
        self.run_pair('foundation', target, obj,
                      ("restart.stall_proposals=60", "restart.w_foundation=0.6",
                       "restart.w_fresh=0.2", "restart.w_best=0.1", "restart.w_elite=0.1"),
                      rng_seed=3)

    def test_deep_seed_is_repaired(self):
        target = load_target('aes-invmixcolumns')
        seed = next(s for s in fixtures.seeds(target) if s.gates == 88)
        obj = Objective("gates", depth_cap=6, soft_depth_slack=1)
        a, b = self.run_pair('invmixcolumns 88@19 cap 6', target, obj,
                             ("restart.stall_proposals=150",),
                             seed=seed.load(target.n_inputs), steps=max(100, STEPS // 2))

    def test_fox_mu4_depth_then_gates(self):
        target = load_target('fox-mu4')
        seed = fixtures.seeds(target)[0].load(target.n_inputs)
        obj = Objective("depth_then_gates", depth_cap=None)
        self.run_pair('fox-mu4 depth_then_gates', target, obj,
                      ("restart.stall_proposals=200",), seed=seed,
                      steps=max(100, STEPS // 2))

    def test_backend_knob(self):
        target = random_target(8, 8, seed=3)
        obj = Objective("gates")
        settings = build(assignments=("engine.backend=native",))
        rec = Recorder(settings)
        events = []
        rec.event = lambda ev, **f: events.append((ev, f))
        e = Engine(target, obj, settings, rng_seed=1, recorder=rec, worker_id="w0")
        self.assertTrue(native_state.is_native(e.state))
        self.assertIn(("backend", "native"), [(ev, f.get("backend")) for ev, f in events])
        settings = build(assignments=("engine.backend=python",))
        e = Engine(target, obj, settings, rng_seed=1, recorder=NullRecorder(None, "w0", settings),
                   worker_id="w0")
        self.assertFalse(native_state.is_native(e.state))


if __name__ == '__main__':
    unittest.main()
