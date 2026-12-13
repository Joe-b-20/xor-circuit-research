#!/usr/bin/env python3
"""Engine step-rate benchmark of XORFlux v9 (``xorflux9``), python vs native kernel.

Purpose: measure proposals per CPU-second of the real ``Engine.step`` loop and guard that a
performance change does not change behaviour by a single bit.  For each case the engine runs in
deterministic mode (the settings of ``tests/test_v9_e0.py``: ``scheduler.cost = work``,
``budget.mode = work``, wall-clock restart triggers off, the wall-clock structural moves off;
every other move in the default set, passed in sorted-name order) for a fixed number of steps
with a fixed engine seed, and the script reports

* steps per CPU-second (``time.process_time`` around the step loop only; construction, root
  building and seed repair are excluded),
* a SHA-256 digest over the ``StepResult`` stream, the final chain state key and the engine RNG
  state.  The digest must be equal on both backends (contract E3) and equal to the value
  recorded in ``EXPECTED`` (``--check``; a behaviour change makes it differ),
* with ``--breakdown``: a second, instrumented run that times every proposal call
  (``core.native_state.propose_on`` on the native backend, ``move.propose`` on the python one)
  and reports the share of step time spent in proposals vs the Python step loop, and each
  move's share of proposal time,
* with ``--production S``: S seconds of the default production configuration
  (``scheduler.cost = seconds``, every move with its default weight, wall-clock timers on) on
  the native backend, for context (not reproducible, no digest),
* with ``--cprofile``: a cProfile of the native run (top functions by own time).

Usage (from anywhere; pin to one CPU for stable numbers)::

    taskset -c 2 python3 search/linear/bench9/perf_steps.py                 # all cases, both backends
    taskset -c 2 python3 search/linear/bench9/perf_steps.py --backends native --check
    taskset -c 2 python3 search/linear/bench9/perf_steps.py --cases joltik5 --breakdown
    python3 search/linear/bench9/perf_steps.py --list

Standard library only.
"""
from __future__ import annotations

import argparse
import cProfile
import dataclasses
import hashlib
import io
import json
import os
import pstats
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent            # search/linear/bench9
LINEAR = HERE.parent                              # search/linear
sys.path.insert(0, str(LINEAR))

DETERMINISTIC = (
    "scheduler.cost=work", "budget.mode=work",
    "restart.stall_seconds=0.0", "restart.root_seconds=0.0",
    *(f"moves.structural.{name}.{knob}=0.0" for name in ("translate", "cores")
      for knob in ("weight", "burst_weight")),
)

#: name -> (map, depth cap, seed file name or None for a fresh root, engine seed,
#:          native steps, python steps, extra settings)
#: The python backend runs ``python steps`` (its digest is over that many steps; the native
#: backend also computes the digest at that step count so the two can be compared).
CASES = {
    "mc4": ("aes-mixcolumns", 4, None, 2, 30000, 3000, ("construct.mix.anneal3=0.0",)),
    "imc5": ("aes-invmixcolumns", 5, "nist-g96-d8.json", 3, 30000, 3000, ()),
    "joltik5": ("joltik", 5, "nist-g44-d7.json", 1, 40000, 4000, ()),
    "fox8c10": ("fox-mu8", 10, "nist-g540-d14.json", 4, 10000, 1000, ()),
    "whirl11": ("whirlpool-maelstrom", 11, "nist-g425-d11.json", 5, 15000, 1500, ()),
    "khazad18": ("khazad", 18, "nist-g366-d18.json", 6, 15000, 1500, ()),
    "aria7": ("aria", 7, "nist-g387-d7.json", 7, 10000, 1000, ()),
}

#: Digests recorded before any optimisation (case -> {steps: digest}); ``--check`` asserts them.
#: Recorded 2026-12-12 on the native and python backends (identical) at HEAD 65769535.
EXPECTED: dict[str, dict[int, str]] = {
    "mc4": {3000: "8b7f84b9b54d18a7", 30000: "eab13d8e73a2b0f7"},
    "imc5": {3000: "dd64cc35b1b2dd68", 30000: "9c041895cc51b081"},
    "joltik5": {4000: "f8d6b1f17c8b6f7a", 40000: "82f7572a8ab90cc4"},
    "fox8c10": {1000: "4a6d9c1c52072afd", 10000: "30afdd92077e8b4e"},
    "whirl11": {1500: "aa2313e01ea635d7", 15000: "2ddb2ac434ecdb0a"},
    "khazad18": {1500: "983cb1449cde539d", 15000: "994c8084fe737fd0"},
    "aria7": {1000: "0570454d5eeb7efa", 10000: "6ecc794c4516ac0f"},
}


def _modules():
    from xorflux9.config.settings import build
    from xorflux9.core.objective import Objective
    from xorflux9.core.target import load_map
    from xorflux9.engine import Engine
    from xorflux9.moves.base import load_all
    from xorflux9.telemetry.recorder import NullRecorder
    return build, Objective, load_map, Engine, load_all, NullRecorder


def make_engine(case: str, backend: str, production: bool = False):
    build, Objective, load_map, Engine, load_all, NullRecorder = _modules()
    map_name, cap, seed_file, rng_seed, _, _, extra = CASES[case]
    if production:
        assignments = [f"engine.backend={backend}", *extra]
    else:
        assignments = [*DETERMINISTIC, *extra, f"engine.backend={backend}"]
    settings = build(assignments=assignments)
    target = load_map(map_name)
    seed = None
    if seed_file is not None:
        path = next(s.path for s in target.seeds if os.path.basename(s.path) == seed_file)
        with open(path) as fh:
            seed = json.load(fh)
    registry = load_all()
    moves = [registry[name](settings) for name in sorted(registry)]
    recorder = NullRecorder(None, "w0", settings)
    t0 = time.perf_counter()
    engine = Engine(target, Objective("gates", depth_cap=cap), settings, rng_seed=rng_seed,
                    recorder=recorder, worker_id="w0", seed_circuit=seed, moves=moves)
    engine.on_record(lambda record: None)
    return engine, time.perf_counter() - t0


class Digest:
    def __init__(self):
        self.h = hashlib.sha256()

    def step(self, res) -> None:
        self.h.update(repr(dataclasses.astuple(res)).encode())

    def final(self, engine) -> str:
        h = self.h.copy()
        h.update(repr(sorted(engine.state.key())).encode())
        h.update(repr(engine.rng.getstate()).encode())
        return h.hexdigest()[:16]


def run_case(case: str, backend: str, steps: int, digest_at: int, breakdown: bool = False,
             profile: bool = False) -> dict:
    """Run ``steps`` steps; the digest is taken after ``digest_at`` steps (<= steps)."""
    engine, build_s = make_engine(case, backend)
    from xorflux9.engine import loop as loop_mod
    timers: dict[str, list] = {}
    restore = []
    if breakdown:
        pc = time.perf_counter
        if engine._native:
            # the engine calls _propose_on (bridge) and, where it exists, _propose_native
            # (a native body); both are timed per move
            def wrap(attr, name_of):
                orig = getattr(loop_mod, attr)

                def timed(a, ctx, _orig=orig, _t=timers, _pc=pc, _name=name_of):
                    t0 = _pc()
                    try:
                        return _orig(a, ctx)
                    finally:
                        e = _t.get(_name(a))
                        if e is None:
                            e = _t[_name(a)] = [0, 0.0]
                        e[0] += 1
                        e[1] += _pc() - t0
                setattr(loop_mod, attr, timed)
                restore.append(lambda: setattr(loop_mod, attr, orig))
            wrap("_propose_on", lambda move: move.name)
            if hasattr(loop_mod, "_propose_native"):
                wrap("_propose_native", lambda body: body.name)
        else:
            for move in engine._moves:
                orig_p = move.propose

                def timed_p(ctx, _orig=orig_p, _name=move.name, _t=timers, _pc=pc):
                    t0 = _pc()
                    try:
                        return _orig(ctx)
                    finally:
                        e = _t.get(_name)
                        if e is None:
                            e = _t[_name] = [0, 0.0]
                        e[0] += 1
                        e[1] += _pc() - t0
                move.propose = timed_p
    dig = Digest()
    digests = {}
    step = engine.step
    prof = cProfile.Profile() if profile else None
    try:
        if prof is not None:
            prof.enable()
        c0, w0 = time.process_time(), time.perf_counter()
        for i in range(1, steps + 1):
            dig.step(step())
            if i == digest_at:
                digests[i] = dig.final(engine)
        c1, w1 = time.process_time(), time.perf_counter()
        if prof is not None:
            prof.disable()
    finally:
        for f in restore:
            f()
    cpu = c1 - c0
    digests[steps] = dig.final(engine)
    digest = digests[digest_at]
    out = {"digests": digests, "case": case, "backend": backend, "steps": steps, "digest_at": digest_at,
           "digest": digest, "cpu_s": cpu, "wall_s": w1 - w0, "steps_per_cpu_s": steps / cpu,
           "build_s": build_s, "final": [engine.cur_g, engine.cur_d],
           "worker_best": [engine.worker_best_g, engine.worker_best_d],
           "restarts": engine.counters["restarts"], "universe": len(engine.state.key())}
    if breakdown:
        total = w1 - w0
        prop = sum(t for _, t in timers.values())
        out["propose_share"] = prop / total
        out["per_move"] = {m: {"calls": n, "share_of_propose": t / prop if prop else 0.0,
                               "us_per_call": 1e6 * t / n}
                           for m, (n, t) in sorted(timers.items(), key=lambda kv: -kv[1][1])}
        out["loop_us_per_step"] = 1e6 * (total - prop) / steps
    if prof is not None:
        s = io.StringIO()
        pstats.Stats(prof, stream=s).sort_stats("tottime").print_stats(30)
        out["cprofile"] = s.getvalue()
    return out


def run_production(case: str, seconds: float) -> dict:
    engine, _ = make_engine(case, "native", production=True)
    step = engine.step
    n = 0
    c0 = time.process_time()
    end = time.perf_counter() + seconds
    while time.perf_counter() < end:
        step()
        n += 1
    cpu = time.process_time() - c0
    return {"case": case, "steps": n, "cpu_s": cpu, "steps_per_cpu_s": n / cpu}


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cases", default=",".join(CASES), help="comma list (default: all)")
    ap.add_argument("--backends", default="python,native")
    ap.add_argument("--scale", type=float, default=1.0, help="multiply the step counts")
    ap.add_argument("--check", action="store_true", help="assert the EXPECTED digests")
    ap.add_argument("--breakdown", action="store_true", help="instrumented run: time shares")
    ap.add_argument("--cprofile", action="store_true", help="cProfile the native run")
    ap.add_argument("--production", type=float, default=0.0,
                    help="seconds of the default production configuration (native)")
    ap.add_argument("--repeat", type=int, default=1, help="timing runs (best is reported)")
    ap.add_argument("--json", help="append the results as JSON lines to this file")
    ap.add_argument("--list", action="store_true")
    args = ap.parse_args(argv)
    if args.list:
        for k, v in CASES.items():
            print(k, v)
        return 0
    cases = [c for c in args.cases.split(",") if c]
    backends = [b for b in args.backends.split(",") if b]
    results = []
    bad = []
    for case in cases:
        _, _, _, _, nsteps, psteps, _ = CASES[case]
        nsteps = max(1, int(nsteps * args.scale))
        psteps = max(1, min(nsteps, int(psteps * args.scale)))
        digests = {}
        for backend in backends:
            steps = nsteps if backend == "native" else psteps
            best = None
            for _ in range(args.repeat):
                r = run_case(case, backend, steps, psteps)
                if best is None or r["cpu_s"] < best["cpu_s"]:
                    best = r
            digests[backend] = best["digest"]
            line = (f"{case:9s} {backend:6s} steps {steps:6d}  {best['steps_per_cpu_s']:9.1f} "
                    f"steps/cpu-s  digest@{psteps} {best['digest']}  final {best['final']} "
                    f"best {best['worker_best']} restarts {best['restarts']} "
                    f"|U| {best['universe']}")
            if steps != psteps:
                line += f"  digest@{steps} {best['digests'][steps]}"
            if args.check:
                exp = EXPECTED.get(case, {})
                known = {k: v for k, v in best["digests"].items() if k in exp}
                if not known:
                    line += "  [no expected digest]"
                elif any(exp[k] != v for k, v in known.items()):
                    line += f"  [DIGEST MISMATCH, expected {exp}]"
                    bad.append((case, backend))
                else:
                    line += f"  [digest ok x{len(known)}]"
            print(line, flush=True)
            results.append(best)
            if args.breakdown or (args.cprofile and backend == "native"):
                r = run_case(case, backend, steps, psteps, breakdown=args.breakdown,
                             profile=args.cprofile and backend == "native")
                if args.breakdown:
                    print(f"    propose {100 * r['propose_share']:.1f}% of step time; "
                          f"loop {r['loop_us_per_step']:.1f} us/step outside propose")
                    for m, d in r["per_move"].items():
                        print(f"      {m:16s} calls {d['calls']:6d}  "
                              f"{100 * d['share_of_propose']:5.1f}% of propose  "
                              f"{d['us_per_call']:9.1f} us/call")
                if "cprofile" in r:
                    print(r["cprofile"])
                if r["digest"] != best["digest"]:
                    print("    [instrumented run digest differs!]")
                    bad.append((case, backend + "-instrumented"))
                results.append({**r, "instrumented": True, "cprofile": None})
        if len(set(digests.values())) > 1:
            print(f"    [BACKENDS DIFFER: {digests}]")
            bad.append((case, "backends"))
        if args.production:
            p = run_production(case, args.production)
            print(f"{case:9s} production native  {p['steps_per_cpu_s']:9.1f} steps/cpu-s "
                  f"({p['steps']} steps)", flush=True)
            results.append({**p, "production": True})
    if args.json:
        with open(args.json, "a") as fh:
            for r in results:
                fh.write(json.dumps(r) + "\n")
    if bad:
        print("FAILED:", bad)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
