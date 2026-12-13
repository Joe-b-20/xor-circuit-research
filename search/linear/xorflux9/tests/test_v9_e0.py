"""E0 (V9-ARCHITECTURE.md section 2): with every v9 option at its default, xorflux9 on the
Python backend follows v8's trajectory exactly.

v8 (``xorflux``, frozen) and v9 (``xorflux9``) are both importable from ``search/linear`` under
distinct names.  Each case builds one engine per package with the same map, objective, seed
circuit, engine seed and settings in deterministic mode (``scheduler.cost = work``,
``budget.mode = work``, seconds-based restart triggers off, the wall-clock structural moves off)
and steps both side by side, comparing every ``StepResult``; at the end it compares the chain
state, the RNG state, counters, restart statistics, the records handed to ``on_record``, the
sequence of telemetry events and the checkpoint (minus clock-derived ages).

Moves are passed in one fixed order (sorted names) to both engines: ``moves.base.load_all()``
returns the registry in module import order, which differs with what the test run imported
first (research/phase-2026-11-09/foundation-restart/IMPLEMENTATION.md, branch phase-2026-11-09).
"""
import dataclasses
import json
import unittest

import xorflux
import xorflux9

assert xorflux.__name__ != xorflux9.__name__

DETERMINISTIC = (
    "scheduler.cost=work", "budget.mode=work",
    "telemetry.epoch_seconds=1000000",   # epoch events are wall-clock: keep them out of the diff
    "restart.stall_seconds=0.0", "restart.root_seconds=0.0",
    *(f"moves.structural.{name}.{knob}=0.0" for name in ("translate", "cores")
      for knob in ("weight", "burst_weight")),
    "telemetry.null_keep_events=1000000",
)

#: Checkpoint entries derived from the clock (ages in seconds): not part of the trajectory.
CLOCK_KEYS = ("restart", "plateau")


def _pkg(name):
    """The modules of one package the test needs."""
    import importlib
    get = lambda mod: importlib.import_module(f"{name}.{mod}")     # noqa: E731
    return {"build": get("config.settings").build,
            "schema": get("config.registry").schema,
            "load_map": get("core.target").load_map,
            "Objective": get("core.objective").Objective,
            "Engine": get("engine").Engine,
            "NullRecorder": get("telemetry.recorder").NullRecorder,
            "load_all": get("moves.base").load_all}


V8, V9 = _pkg("xorflux"), _pkg("xorflux9")


def make(pkg, map_name, cap, seeded, rng_seed, extra=(), v9=False):
    assignments = list(DETERMINISTIC) + list(extra)
    if v9 and "engine.backend" in pkg["schema"]().knobs:
        assignments.append("engine.backend=python")
    settings = pkg["build"](assignments=assignments)
    target = pkg["load_map"](map_name)
    seed = None
    if seeded:
        with open(target.seeds[0].path) as fh:
            seed = json.load(fh)
    registry = pkg["load_all"]()
    moves = [registry[name](settings) for name in sorted(registry)]
    recorder = pkg["NullRecorder"](None, "w0", settings)
    engine = pkg["Engine"](target, pkg["Objective"]("gates", depth_cap=cap), settings,
                           rng_seed=rng_seed, recorder=recorder, worker_id="w0",
                           seed_circuit=seed, moves=moves)
    records = []

    def save(record):
        records.append((record["kind"], record["gate_count"], record["depth"],
                        tuple(record["values"]), record["it"], record["move"]))
        return None
    engine.on_record(save)
    return engine, records


def untimed(data):
    """``data`` without wall-clock measurements (keys ``*_s`` and ``seconds``: root build
    times, polish times), recursively."""
    if isinstance(data, dict):
        return {k: untimed(v) for k, v in data.items()
                if not (isinstance(k, str) and (k.endswith("_s") or k == "seconds"))}
    if isinstance(data, (list, tuple)):
        return [untimed(v) for v in data]
    return data


def strip(checkpoint):
    """A checkpoint as JSON, without clock-derived entries."""
    return untimed(json.loads(json.dumps(
        {k: v for k, v in checkpoint.items() if k not in CLOCK_KEYS})))


#: v9 checkpoint keys that v8 does not write (DESIGN.md "Deviations from v8": A4 lineage).
V9_ONLY_KEYS = ("lineage",)


def v8_view(checkpoint):
    """A v9 checkpoint in v8's format: the documented format deviations removed (DESIGN.md
    "Deviations from v8").  Only the representation differs, not the state:

    * A1: ``scheduler.exact`` (raw sums, scale, cached probabilities) is dropped; the v8 keys
      ``R``/``N``/``W`` hold the same normalised sums v8 writes;
    * A2: depth3's ordered ``pairing`` lists become v8's ``{str(parent): pairs}`` objects;
    * A4: ``lineage`` is dropped; an expired repair waiting for the next periodic check
      (``chain.repair_expired``) is dropped (v8 lost it)."""
    data = json.loads(json.dumps(checkpoint))
    for key in V9_ONLY_KEYS:
        data.pop(key, None)
    data.get("scheduler", {}).pop("exact", None)
    data.get("chain", {}).pop("repair_expired", None)
    d3 = data.get("moves", {}).get("depth3.anneal")
    for snap in (d3, (d3 or {}).get("best")):
        if snap and isinstance(snap.get("pairing"), list):
            snap["pairing"] = {str(m): pr for m, pr in snap["pairing"]}
    return data


class E0Test(unittest.TestCase):
    """Each case: (map, depth cap, start from the map's NIST seed, engine seed, steps, extra)."""

    def run_case(self, map_name, cap, seeded, rng_seed, steps, extra=()):
        a, rec_a = make(V8, map_name, cap, seeded, rng_seed, extra)
        b, rec_b = make(V9, map_name, cap, seeded, rng_seed, extra, v9=True)
        self.assertEqual([m.name for m in a._moves], [m.name for m in b._moves])
        self.assertEqual((a.source, untimed(a.root)), (b.source, untimed(b.root)))
        for i in range(steps):
            ra, rb = dataclasses.astuple(a.step()), dataclasses.astuple(b.step())
            if ra != rb:
                self.fail(f"{map_name}: StepResult differs at step {i + 1}: {ra} != {rb}")
        self.assertEqual(a.state.key(), b.state.key())
        self.assertEqual(a.rng.getstate(), b.rng.getstate())
        self.assertEqual(a.counters, b.counters)
        self.assertEqual(a.restarter.by_source, b.restarter.by_source)
        self.assertEqual(a.restarter.by_reason, b.restarter.by_reason)
        self.assertEqual(rec_a, rec_b)
        # v9 adds one informational event at start, ``backend`` (which kernel and why).
        self.assertEqual([e["ev"] for e in a.recorder.events],
                         [e["ev"] for e in b.recorder.events if e["ev"] != "backend"])
        # Neither engine took a checkpoint while stepping (E0 holds for such runs; checkpoints
        # change v8's trajectory, DESIGN.md "Deviations from v8" A1).  The final checkpoints
        # hold the same state; v9 writes it in a format with the documented additions.
        ca, cb = a.checkpoint(), v8_view(b.checkpoint())
        self.assertEqual(set(ca), set(cb))               # no other v9-only checkpoint keys
        self.assertEqual(strip(ca), strip(cb))
        # Nothing of the opt-in features ran.
        self.assertIsNone(b._pin)
        self.assertNotIn("foundation", b.restarter.by_source)
        self.assertNotIn("adopt", b.restarter.by_reason)
        return a, b

    def test_joltik_cap5_nist_seed(self):
        # NIST's 44@7 is deeper than cap 5: the seed-repair path runs first.
        self.run_case("joltik", 5, True, 1, 2500)

    def test_mixcolumns_cap4_fresh_root(self):
        # anneal3 roots take ~20 s per engine on this map; the other constructors are cheap.
        self.run_case("aes-mixcolumns", 4, False, 2, 2500, extra=("construct.mix.anneal3=0.0",))

    def test_fox_mu4_nist_seed_uncapped(self):
        self.run_case("fox-mu4", None, True, 3, 2000)

    def test_joltik_cap5_forced_restarts(self):
        a, _ = self.run_case("joltik", 5, False, 4, 2500,
                             extra=("restart.stall_proposals=150",))
        self.assertGreaterEqual(a.counters["restarts"], 2, "the restart path must run")


if __name__ == "__main__":
    unittest.main()
