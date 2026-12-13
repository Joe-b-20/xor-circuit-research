#!/usr/bin/env python3
"""Trajectory recorder and differ for XORFlux engines (v8 ``xorflux`` vs v9 ``xorflux9``).

Purpose: decide whether two engine configurations run *the same algorithm* (contract E0/E3 in
``search/linear/xorflux9/V9-ARCHITECTURE.md``).  With ``scheduler.cost = work`` and
``budget.mode = work`` an engine step is meant to be a pure function of the engine state, so
two engines that implement the same algorithm must produce the same ``StepResult`` stream,
chain states, RNG states, records and checkpoints.

Commands
--------
``record``  build the engine exactly like ``<pkg> quick`` does (the package's own ``cmd_quick``:
            settings layering, seed handling, freeze, ``WorkerProcess`` with the real
            ``RecordWriter``), but drive ``engine.step()`` N times and write one JSONL line per
            step.  One package per process.
``diff``    first divergence between two recordings (with context), or "identical: N steps".
``matrix``  run a spec of (map, cap, start, seed, steps, variant) for two engine configurations,
            each recording in its own pinned subprocess, and print identical / diverged-at.

What ``record`` forces (and writes into the header): ``scheduler.cost=work``,
``budget.mode=work`` and, unless ``--keep-wall-timers``, ``restart.stall_seconds=0`` and
``restart.root_seconds=0`` (those triggers read the wall clock and would make long recordings
irreproducible; use ``restart.stall_proposals``/``stall_work`` for replayable restarts).
Anything given with ``--set`` is applied after the forced values.

Recording format (JSONL): line 1 ``{"kind": "header", ...}``; then one ``{"kind": "step",
...}`` per step with every ``StepResult`` field, and every ``--stride`` steps the digests
``S`` (sorted chain values), ``R`` (engine RNG state), ``P`` (proposal RNG state), ``K``
(scheduler sums), plus ``chain`` (engine chain sequence), ``restarts``, ``phase_now``,
``cb`` (chain best), ``wb`` (worker best); every ``--deep-stride`` steps ``M`` (move-memory
digest); then ``{"kind": "final", ...}`` (frontier, worker best, records with their independent
re-verification by ``circuits/check.py``, a digest of ``engine.checkpoint()`` with volatile
fields removed, counters, timing).

Standard library only.  Run from anywhere; paths are resolved against the repository root.
"""
from __future__ import annotations

import argparse
import contextlib
import dataclasses
import hashlib
import importlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent            # search/linear/bench9
LINEAR = HERE.parent                              # search/linear
REPO = LINEAR.parent.parent                       # repository root
CIRCUITS = REPO / "circuits"

FORMAT = 1
#: Checkpoint keys that hold wall-clock readings or backend markers (removed before hashing).
VOLATILE_KEYS = {"root_age_s", "best_age_s", "entry_t", "last_t", "t", "utc", "saved_utc",
                 "wall_s", "cpu_s", "seconds", "build_s", "backend", "native"}
#: Step-line keys that are never compared (informational only).
UNCOMPARED = {"kind", "t"}
#: Digests of engine internals (chain values, RNGs, scheduler sums, move memory, archive).
HASH_FIELDS = {"S", "R", "P", "K", "M", "Ar"}


# ============================================================================================
# helpers
# ============================================================================================
def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()[:16]


def canon(obj) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), default=repr)


def strip_volatile(obj):
    """Copy of a JSON-like object without keys that hold wall-clock time or backend markers."""
    if isinstance(obj, dict):
        return {k: strip_volatile(v) for k, v in obj.items()
                if k not in VOLATILE_KEYS and "backend" not in str(k).lower()}
    if isinstance(obj, (list, tuple)):
        return [strip_volatile(v) for v in obj]
    return obj


def resolve_path(text: str) -> str:
    """An absolute path for a file argument given relative to cwd or the repository root."""
    p = Path(text)
    if p.is_absolute():
        return str(p)
    if p.exists():
        return str(p.resolve())
    return str((REPO / p).resolve())


def map_matrix_path(name: str) -> Path | None:
    p = CIRCUITS / name / f"{name}.mat.txt"
    if p.is_file():
        return p
    q = Path(name)
    return q if q.is_file() and q.name.endswith(".mat.txt") else None


def _circuits_modules():
    """``circuits/check.py`` and ``circuits/add.py``: the repository's independent checker and
    its NCFF writer (they share no code with the search packages)."""
    sys.path.insert(0, str(CIRCUITS))
    try:
        import check as circuits_check            # noqa: F401
        import add as circuits_add                # noqa: F401
    finally:
        sys.path.pop(0)
    return circuits_check, circuits_add


def independent_check(circuit_json: Path | dict, matrix: Path, gates: int | None = None,
                      depth: int | None = None) -> str | None:
    """Re-verify a record with the repository's independent checker.

    The record's circuit JSON (index-pair gates, ``outputSignals``) is written as NIST circuit
    text by ``circuits/add.py:ncff`` (XNOR where the map has output constants) and checked by
    ``circuits/check.py:check`` against ``matrix``: every output equal to its row, gate count
    and depth equal to the claimed ``gates``/``depth`` (default: the JSON's own claims).
    Returns None when it verifies, else the reason."""
    chk, add = _circuits_modules()
    rec = json.loads(Path(circuit_json).read_text()) if not isinstance(circuit_json, dict) \
        else circuit_json
    rows, consts, n = chk.read_matrix(matrix)
    outs = list(rec.get("outputSignals") or [])
    gates = rec.get("gateCount") if gates is None else gates
    depth = rec.get("depth") if depth is None else depth
    if rec.get("inputCount") not in (None, n):
        return f"input count {rec.get('inputCount')} != {n}"
    if len(outs) != len(rows):
        return f"{len(outs)} output signals, map has {len(rows)} rows"
    if len(set(outs)) != len(outs) or (outs and min(outs) < n):
        return "unsupported: outputs are not distinct gates (checker cannot express it)"
    try:
        _, text = add.ncff(rec, matrix.name.split(".")[0], n, outs, consts, [])
    except Exception as exc:                      # noqa: BLE001
        return f"ncff writer raised {type(exc).__name__}: {exc}"
    with tempfile.TemporaryDirectory(prefix="bench9-check-") as tmp:
        # check.py takes the claimed (gates, depth) from the file name.
        named = Path(tmp) / f"record-xor{gates}-depth{depth}.circ.txt"
        named.write_text(text)
        try:
            result = chk.check(named, rows, consts, n)
        except Exception as exc:                  # noqa: BLE001 - a parse failure is a failure
            return f"checker raised {type(exc).__name__}: {exc}"
    if isinstance(result, tuple) and tuple(result) == (gates, depth):
        return None
    return str(result)


# ============================================================================================
# record (runs inside one process with one package)
# ============================================================================================
def _known_keys(pkg: str) -> set[str]:
    reg = importlib.import_module(pkg + ".config.registry")
    return set(reg.schema().knobs)


def _split_sets(pkg: str, sets: list[str]) -> tuple[list[str], list[str]]:
    """(applied, ignored): ``--set`` assignments whose key the package does not know are
    dropped (v8 has no ``engine.backend``) and reported in the header."""
    known = _known_keys(pkg)
    applied, ignored = [], []
    for item in sets:
        key = item.split("=", 1)[0].strip()
        (applied if key in known else ignored).append(item)
    return applied, ignored


def source_digest(pkg_dir: Path) -> dict:
    """SHA-256 over the package's Python sources (tests and caches excluded) and the native
    directory's file list, so a recording says which code produced it."""
    h = hashlib.sha256()
    n = 0
    for p in sorted(pkg_dir.rglob("*")):
        rel = p.relative_to(pkg_dir).as_posix()
        if "__pycache__" in rel or rel.startswith("tests/") or not p.is_file():
            continue
        if p.suffix in (".py", ".cpp", ".hpp", ".h", ".c", ".toml"):
            h.update(rel.encode() + b"\0" + p.read_bytes() + b"\0")
            n += 1
    return {"sha256": h.hexdigest()[:16], "files": n}


def _step_fields(result) -> dict:
    if dataclasses.is_dataclass(result):
        return {f.name: getattr(result, f.name) for f in dataclasses.fields(result)}
    return dict(vars(result))


def _engine_probe(engine, deep: bool) -> dict:
    """Digests of the engine's internal state (read-only: nothing here mutates the engine)."""
    out = {}
    try:
        out["S"] = sha(",".join(map(str, sorted(engine.state.values()))))
    except Exception as exc:                      # noqa: BLE001
        out["S"] = f"error:{type(exc).__name__}"
    out["R"] = sha(repr(engine.rng.getstate()))
    prng = getattr(engine, "_prng", None)
    if prng is not None:
        out["P"] = sha(repr(prng.getstate()))
    sch = getattr(engine, "scheduler", None)
    if sch is not None:
        out["K"] = sha(repr((getattr(sch, "scale", None), getattr(sch, "R", None),
                             getattr(sch, "N", None), getattr(sch, "W", None),
                             getattr(sch, "pulls", None), getattr(sch, "_since_refresh", None))))
    out["chain"] = getattr(engine, "chain_seq", None)
    out["restarts"] = (getattr(engine, "counters", {}) or {}).get("restarts")
    out["phase_now"] = getattr(getattr(engine, "phase", None), "phase", None)
    out["cb"] = [getattr(engine, "chain_best_g", None), getattr(engine, "chain_best_d", None)]
    out["wb"] = [getattr(engine, "worker_best_g", None), getattr(engine, "worker_best_d", None)]
    if deep:
        mem = {}
        for m in getattr(engine, "_moves", []):
            try:
                mem[m.name] = m.state()
            except Exception as exc:              # noqa: BLE001
                mem[m.name] = f"error:{type(exc).__name__}"
        out["M"] = sha(canon(mem))
        arch = getattr(engine, "archive", None)
        if arch is not None and hasattr(arch, "state"):
            out["Ar"] = sha(canon(arch.state()))
    return out


def cmd_record(args) -> int:
    sys.path.insert(0, str(LINEAR))
    # BENCH9_PKG_ROOT: a directory holding a frozen copy of the package (e.g. a snapshot of
    # xorflux9 taken before a long matrix, so concurrent edits by others do not leak into it).
    root = os.environ.get("BENCH9_PKG_ROOT")
    if root:
        sys.path.insert(0, root)
    pkg = args.pkg
    cli = importlib.import_module(pkg + ".cli")
    worker_mod = importlib.import_module(pkg + ".campaign.worker")
    pkg_dir = Path(importlib.import_module(pkg).__file__).resolve().parent

    forced = ["scheduler.cost=work", "budget.mode=work"]
    if not args.keep_wall_timers:
        forced += ["restart.stall_seconds=0", "restart.root_seconds=0"]
    applied, ignored = _split_sets(pkg, forced + list(args.set))

    out = Path(args.out).resolve()
    out.parent.mkdir(parents=True, exist_ok=True)
    run_dir = Path(args.workdir).resolve() if args.workdir else out.with_suffix(".run")
    if run_dir.exists():
        if not (run_dir / "plan.json").exists() and any(run_dir.iterdir()):
            raise SystemExit(f"refusing to delete {run_dir}: not a run directory")
        shutil.rmtree(run_dir)

    seed_spec = args.seed_circuit or "target"
    if seed_spec not in ("target", "root") and not seed_spec.startswith("root:"):
        seed_spec = resolve_path(seed_spec)
    target_spec = args.map
    if "/" in target_spec or target_spec.endswith((".txt", ".json")):
        target_spec = resolve_path(target_spec)
    argv = ["quick", target_spec, "--seconds", "0", "--seed", str(args.seed), "--out",
            str(run_dir), "--objective", args.objective, "--seeds", seed_spec]
    if args.depth_cap is not None and str(args.depth_cap).lower() != "none":
        argv += ["--depth-cap", str(int(args.depth_cap))]
    for item in applied:
        argv += ["--set", item]

    fh = open(out, "w", encoding="utf-8")
    state = {"lines": 0}

    def emit(obj):
        fh.write(json.dumps(obj, separators=(",", ":"), default=repr) + "\n")
        state["lines"] += 1

    resume_at = args.resume_at or 0
    ckpt_at = args.checkpoint_at or 0
    stride = max(1, args.stride)
    deep_stride = max(1, args.deep_stride)
    timing = {}

    def driver(run_dir_, wid, seconds, backend=None):      # replaces run_standalone
        link = worker_mod.DeadlineLink(None)
        w = worker_mod.WorkerProcess(run_dir_, wid, link, backend=backend, standalone_pool=True)
        plan = w.plan
        spec = w.spec
        w.write_status("starting")
        t_build = time.perf_counter()
        engine = w.start_engine()
        timing["build_s"] = time.perf_counter() - t_build
        emit({"kind": "header", "format": FORMAT, "pkg": pkg, "pkg_dir": str(pkg_dir),
              "source": source_digest(pkg_dir),
              "map": args.map, "depth_cap": args.depth_cap, "objective": args.objective,
              "seed_circuit": seed_spec, "seed": args.seed, "steps": args.steps,
              "stride": stride, "deep_stride": deep_stride, "resume_at": resume_at,
              "checkpoint_at": ckpt_at, "sets_applied": applied, "sets_ignored": ignored,
              "rng_seed": spec.get("rng_seed"), "worker": wid, "seed_entry": spec.get("seed"),
              "settings_sha256": spec.get("settings_sha256"),
              "python": sys.version.split()[0],
              "hash_seed": os.environ.get("PYTHONHASHSEED"),
              "engine_class": f"{type(engine).__module__}.{type(engine).__name__}",
              "state_class": f"{type(engine.state).__module__}.{type(engine.state).__name__}",
              "moves": [m.name for m in getattr(engine, "_moves", [])],
              "label": args.label})
        emit({"kind": "start", **_engine_probe(engine, True),
              "cur": [engine.cur_g, engine.cur_d], "root": engine.root,
              "source": engine.source})
        cpu0, wall0 = time.process_time(), time.perf_counter()
        resumed = False
        for i in range(1, args.steps + 1):
            if resume_at and i == resume_at + 1:
                # The production path: checkpoint.json through JSON, a new WorkerProcess on the
                # same directory, Engine.resume via start_engine().
                w.checkpoint()
                w.recorder.close("traj resume")
                w = worker_mod.WorkerProcess(run_dir_, wid, link, backend=backend,
                                             standalone_pool=True)
                engine = w.start_engine()
                resumed = True
                emit({"kind": "resumed", "at": resume_at, **_engine_probe(engine, True)})
            elif ckpt_at and i == ckpt_at + 1:
                w.checkpoint()                       # in-process checkpoint, no resume
                emit({"kind": "checkpointed", "at": ckpt_at, **_engine_probe(engine, True)})
            r = engine.step()
            line = {"kind": "step", **_step_fields(r)}
            if i % stride == 0 or i == args.steps:
                line.update(_engine_probe(engine, i % deep_stride == 0 or i == args.steps))
            emit(line)
        timing["steps_cpu_s"] = time.process_time() - cpu0
        timing["steps_wall_s"] = time.perf_counter() - wall0

        # ---- final summary --------------------------------------------------------------
        matrix = map_matrix_path(args.map) if not args.map.endswith(".json") else None
        records = []
        for e in w.writer.entries:
            rec = {"gates": e.get("gates"), "depth": e.get("depth"),
                   "dag": e.get("dag_sha256"), "kind": e.get("kind"), "it": e.get("it"),
                   "move": e.get("move"), "ref": e.get("ref")}
            cj = run_dir_ / e["path"]
            if matrix is not None and cj.is_file():
                rec["check"] = independent_check(cj, matrix, e["gates"], e["depth"]) or "ok"
            else:
                rec["check"] = "not run"
            records.append(rec)
        wbv = getattr(engine, "worker_best_values", None)
        final = {"kind": "final", "steps": args.steps, "it": engine.it,
                 "frontier": [list(p) for p in engine.frontier],
                 "worker_best": [engine.worker_best_g, engine.worker_best_d],
                 "worker_best_values": None if wbv is None else sha(",".join(map(str, sorted(wbv)))),
                 "chain_best": [engine.chain_best_g, engine.chain_best_d],
                 "cur": [engine.cur_g, engine.cur_d], "chain": engine.chain_seq,
                 "counters": dict(engine.counters),
                 "restarts_by": {"reason": dict(engine.restarter.by_reason),
                                 "source": dict(engine.restarter.by_source)},
                 "records": records, "resumed": resumed}
        final.update(_engine_probe(engine, True))
        ck = strip_volatile(json.loads(json.dumps(engine.checkpoint(), default=repr)))
        final["checkpoint_sha"] = sha(canon(ck))
        final["checkpoint_sections"] = {k: sha(canon(v)) for k, v in sorted(ck.items())}
        final["timing"] = timing                    # not compared
        emit(final)
        w.write_status("stopped")
        w.recorder.close("traj done")
        return 0

    worker_mod.run_standalone = driver
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            parser = cli.build_parser()
            ns = parser.parse_args(argv)
            code = ns.func(ns)
    except SystemExit:
        raise
    except BaseException as exc:                    # noqa: BLE001 - record the failure in the file
        import traceback
        emit({"kind": "error", "type": type(exc).__name__, "message": str(exc),
              "traceback": traceback.format_exc()})
        fh.close()
        print(f"record failed: {type(exc).__name__}: {exc}", file=sys.stderr)
        return 1
    fh.close()
    if not args.keep_run:
        shutil.rmtree(run_dir, ignore_errors=True)
    if code:
        print(buf.getvalue(), file=sys.stderr)
    return code or 0


# ============================================================================================
# diff
# ============================================================================================
def load_traj(path) -> dict:
    header, start, steps, final, error, events = None, None, [], None, None, []
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            raw = raw.strip()
            if not raw:
                continue
            try:
                obj = json.loads(raw)
            except ValueError:
                continue                           # torn last line
            kind = obj.get("kind")
            if kind == "header":
                header = obj
            elif kind == "start":
                start = obj
            elif kind == "step":
                steps.append(obj)
            elif kind == "final":
                final = obj
            elif kind == "error":
                error = obj
            else:
                events.append(obj)
    return {"header": header, "start": start, "steps": steps, "final": final, "error": error,
            "events": events}


def _cmp(a: dict, b: dict, skip=UNCOMPARED) -> list[str]:
    keys = (set(a) & set(b)) - set(skip)
    return sorted(k for k in keys if a[k] != b[k])


def _fmt_step(s: dict) -> str:
    return (f"it={s.get('it')} {s.get('move')} [{s.get('phase')}] "
            f"{s.get('gates_before')}@{s.get('depth_before')}->{s.get('gates_after')}@"
            f"{s.get('depth_after')} acc={int(bool(s.get('accepted')))} "
            f"neu={int(bool(s.get('neutral')))} ic={int(bool(s.get('improved_chain')))} "
            f"iw={int(bool(s.get('improved_worker')))} work={s.get('work')}")


FINAL_COMPARED = ("it", "frontier", "worker_best", "worker_best_values", "chain_best", "cur",
                  "chain", "counters", "restarts_by", "records", "S", "R", "P", "K", "M",
                  "checkpoint_sha")


def diff_trajs(a: dict, b: dict, context: int = 3) -> dict:
    """Comparison of two loaded recordings: ``{"status": identical|diverged|error|short, ...}``."""
    if a["error"] or b["error"]:
        return {"status": "error", "a_error": a["error"] and a["error"]["message"],
                "b_error": b["error"] and b["error"]["message"]}
    if a["start"] and b["start"]:
        s0a, s0b = strip_volatile(a["start"]), strip_volatile(b["start"])
        d = _cmp(s0a, s0b)
        if d:
            return {"status": "diverged", "step": 0, "fields": d,
                    "a": {k: s0a.get(k) for k in d}, "b": {k: s0b.get(k) for k in d},
                    "context": []}
    sa, sb = a["steps"], b["steps"]
    n = min(len(sa), len(sb))
    for i in range(n):
        d = _cmp(sa[i], sb[i])
        if d:
            res = {"status": "diverged", "step": sa[i].get("it", i + 1), "index": i,
                   "fields": d, "a": {k: sa[i].get(k) for k in d},
                   "b": {k: sb[i].get(k) for k in d},
                   "step_a": _fmt_step(sa[i]), "step_b": _fmt_step(sb[i]),
                   "context": [_fmt_step(s) for s in sa[max(0, i - context):i]],
                   "hash_only": all(k in HASH_FIELDS for k in d)}
            # An internal digest can differ while the search itself (moves, scores, work,
            # chain/phase/restart counters) still agrees: find the first observable divergence.
            res["observable_step"] = None
            for j in range(i, n):
                d2 = [k for k in _cmp(sa[j], sb[j]) if k not in HASH_FIELDS]
                if d2:
                    res["observable_step"] = sa[j].get("it", j + 1)
                    res["observable_fields"] = d2
                    res["observable_a"] = _fmt_step(sa[j])
                    res["observable_b"] = _fmt_step(sb[j])
                    break
            return res
    if len(sa) != len(sb):
        return {"status": "short", "steps": n, "a_steps": len(sa), "b_steps": len(sb)}
    fa, fb = a["final"] or {}, b["final"] or {}
    d = [k for k in FINAL_COMPARED if k in fa and k in fb and fa[k] != fb[k]]
    if d:
        sec = []
        ca, cb = fa.get("checkpoint_sections", {}), fb.get("checkpoint_sections", {})
        sec = sorted(k for k in set(ca) & set(cb) if ca[k] != cb[k])
        only = sorted(set(ca) ^ set(cb))
        return {"status": "diverged", "step": "final", "fields": d, "steps": n,
                "checkpoint_sections": sec, "checkpoint_sections_only_one": only,
                "a": {k: fa.get(k) for k in d if k != "records"},
                "b": {k: fb.get(k) for k in d if k != "records"}}
    bad = [r for r in (fa.get("records") or []) + (fb.get("records") or [])
           if r.get("check") not in ("ok", "not run")]
    return {"status": "identical", "steps": n, "records": len(fa.get("records") or []),
            "record_check_failures": bad,
            "final_sections_only_one": sorted(set(fa.get("checkpoint_sections", {}))
                                              ^ set(fb.get("checkpoint_sections", {})))}


def describe(res: dict) -> str:
    st = res["status"]
    if st == "identical":
        s = f"identical: {res['steps']} steps, {res['records']} records"
        if res.get("record_check_failures"):
            s += f"; RECORD CHECK FAILURES: {res['record_check_failures']}"
        return s
    if st == "error":
        return f"error: a={res.get('a_error')} b={res.get('b_error')}"
    if st == "short":
        return f"different lengths after {res['steps']} identical steps ({res['a_steps']} vs {res['b_steps']})"
    if res["step"] == "final":
        return (f"steps identical ({res['steps']}) but final differs in {res['fields']}"
                f" (checkpoint sections {res['checkpoint_sections']})")
    lines = [f"diverged at step {res['step']}: fields {res['fields']}"
             + ("  (hash-only: the StepResult fields still agree)" if res.get("hash_only") else "")]
    if res.get("step_a"):
        lines.append(f"  A: {res['step_a']}")
        lines.append(f"  B: {res['step_b']}")
    for k in res["fields"]:
        lines.append(f"  {k}: A={res['a'].get(k)!r} B={res['b'].get(k)!r}")
    if res.get("context"):
        lines.append("  preceding steps (identical in both):")
        lines += [f"    {c}" for c in res["context"]]
    if res.get("hash_only"):
        if res.get("observable_step") is None:
            lines.append("  no observable divergence afterwards (StepResult, chain, phase, "
                         "restart and best fields agree to the end)")
        else:
            lines.append(f"  first observable divergence at step {res['observable_step']}: "
                         f"{res['observable_fields']}")
            lines.append(f"    A: {res['observable_a']}")
            lines.append(f"    B: {res['observable_b']}")
    return "\n".join(lines)


def cmd_diff(args) -> int:
    a, b = load_traj(args.a), load_traj(args.b)
    res = diff_trajs(a, b, args.context)
    if args.json:
        print(json.dumps(res, indent=1, default=repr))
    else:
        print(describe(res))
    return 0 if res["status"] == "identical" else 1


# ============================================================================================
# matrix
# ============================================================================================
def parse_config(text: str) -> dict:
    """``pkg=xorflux,set=engine.backend=python,env=PYTHONHASHSEED=1,label=v8[,root=DIR]`` -> dict."""
    cfg = {"pkg": None, "set": [], "env": {}, "label": None}
    for item in [x for x in text.split(",") if x.strip()]:
        key, _, value = item.partition("=")
        key = key.strip()
        if key == "pkg":
            cfg["pkg"] = value.strip()
        elif key == "set":
            cfg["set"].append(value.strip())
        elif key == "env":
            k, _, v = value.partition("=")
            cfg["env"][k.strip()] = v
        elif key == "label":
            cfg["label"] = value.strip()
        elif key == "root":
            # directory holding the package (a frozen snapshot laid out as
            # <snap>/search/linear/<pkg>); recordings import it first via BENCH9_PKG_ROOT
            cfg["root"] = value.strip()
            cfg["env"]["BENCH9_PKG_ROOT"] = value.strip()
        else:
            raise SystemExit(f"config item {item!r}: use pkg=, set=, env=, label=, root=")
    if not cfg["pkg"]:
        raise SystemExit(f"config {text!r} needs pkg=")
    if not cfg["label"]:
        cfg["label"] = sha(text)[:6] + "-" + cfg["pkg"]
    return cfg


def parse_cpus(text: str) -> list[int]:
    cpus = []
    for part in text.split(","):
        if "-" in part:
            lo, hi = part.split("-")
            cpus += list(range(int(lo), int(hi) + 1))
        elif part.strip():
            cpus.append(int(part))
    return cpus


def load_spec(path) -> dict:
    import tomllib
    with open(path, "rb") as fh:
        return tomllib.load(fh)


def expand_spec(spec: dict) -> list[dict]:
    """One job description per (case, variant, seed)."""
    defaults = spec.get("defaults", {})
    variants = spec.get("variant", {})
    jobs = []
    for case in spec.get("case", []):
        merged = {**defaults, **case}
        for vname in merged.get("variants", ["default"]):
            var = variants.get(vname, {})
            if vname not in variants and vname != "default":
                raise SystemExit(f"case {case.get('name')}: unknown variant {vname!r}")
            steps = int(var.get("steps", merged.get("steps", 1000)))
            for seed in merged.get("seeds", [1]):
                job = {"case": merged["name"], "variant": vname, "seed": int(seed),
                       "map": merged["map"], "cap": merged.get("cap"),
                       "objective": merged.get("objective", "gates"),
                       "start": var.get("start", merged.get("start", "target")),
                       "steps": steps,
                       "stride": int(merged.get("stride", 1)),
                       "deep_stride": int(merged.get("deep_stride", 200)),
                       "set": list(defaults.get("set", [])) + list(case.get("set", []))
                       + list(var.get("set", [])),
                       "resume_at": var.get("resume_at"), "checkpoint_at": var.get("checkpoint_at"),
                       "keep_wall_timers": bool(var.get("keep_wall_timers", False)),
                       "expect": var.get("expect", "identical"),
                       "compare_to": var.get("compare_to")}
                if isinstance(job["resume_at"], float):          # fraction of the steps
                    job["resume_at"] = max(1, int(job["resume_at"] * steps))
                if isinstance(job["checkpoint_at"], float):
                    job["checkpoint_at"] = max(1, int(job["checkpoint_at"] * steps))
                jobs.append(job)
    return jobs


def job_name(job: dict) -> str:
    return f"{job['case']}__{job['variant']}__s{job['seed']}"


def record_cmd(job: dict, cfg: dict, out: Path) -> list[str]:
    cmd = [sys.executable, str(Path(__file__).resolve()), "record", "--pkg", cfg["pkg"],
           "--map", job["map"], "--seed", str(job["seed"]), "--steps", str(job["steps"]),
           "--objective", job["objective"], "--seed-circuit", str(job["start"]),
           "--stride", str(job["stride"]), "--deep-stride", str(job["deep_stride"]),
           "--out", str(out), "--label", cfg["label"]]
    if job["cap"] is not None:
        cmd += ["--depth-cap", str(job["cap"])]
    if job["resume_at"]:
        cmd += ["--resume-at", str(job["resume_at"])]
    if job["checkpoint_at"]:
        cmd += ["--checkpoint-at", str(job["checkpoint_at"])]
    if job["keep_wall_timers"]:
        cmd += ["--keep-wall-timers"]
    for s in job["set"] + cfg["set"]:
        cmd += ["--set", s]
    return cmd


def run_pinned(tasks: list[tuple[str, list[str], dict, Path]], cpus: list[int],
               log=print) -> dict:
    """Run ``(name, cmd, env, logfile)`` tasks, one per CPU of ``cpus`` at a time, each pinned
    with taskset.  Returns ``{name: (returncode, cpu_seconds, wall_seconds)}``."""
    free = list(cpus)
    queue = list(tasks)
    running = {}
    results = {}
    while queue or running:
        while queue and free:
            name, cmd, env, logfile = queue.pop(0)
            cpu = free.pop(0)
            full = ["taskset", "-c", str(cpu)] + cmd
            fh = open(logfile, "w")
            proc = subprocess.Popen(full, stdout=fh, stderr=subprocess.STDOUT, cwd=str(REPO),
                                    env={**os.environ, **env})
            running[proc.pid] = (proc, name, cpu, fh, time.perf_counter())
        pid, status, ru = os.wait4(-1, 0)
        if pid not in running:
            continue
        proc, name, cpu, fh, t0 = running.pop(pid)
        proc.returncode = os.waitstatus_to_exitcode(status)
        fh.close()
        free.append(cpu)
        results[name] = (proc.returncode, ru.ru_utime + ru.ru_stime, time.perf_counter() - t0)
        log(f"  done {name} rc={proc.returncode} cpu={ru.ru_utime + ru.ru_stime:.1f}s "
            f"({len(results)}/{len(tasks)})")
    return results


def cmd_matrix(args) -> int:
    spec = load_spec(args.spec)
    jobs = expand_spec(spec)
    if args.only:
        jobs = [j for j in jobs if any(o in job_name(j) for o in args.only)]
    ca, cb = parse_config(args.a), parse_config(args.b)
    if ca["label"] == cb["label"]:
        cb["label"] += "-b"
    outdir = Path(args.out or f"/tmp/bench9/traj/{Path(args.spec).stem}").resolve()
    for c in (ca, cb):
        (outdir / c["label"]).mkdir(parents=True, exist_ok=True)
    tasks = []
    for job in jobs:                               # interleave A and B
        for c in (ca, cb):
            out = outdir / c["label"] / f"{job_name(job)}.jsonl"
            if args.reuse and out.is_file() and load_traj(out)["final"] is not None:
                continue
            tasks.append((f"{c['label']}/{job_name(job)}", record_cmd(job, c, out), c["env"],
                          out.with_suffix(".log")))
    print(f"matrix {args.spec}: {len(jobs)} jobs x 2 configs, {len(tasks)} to run on CPUs "
          f"{args.cpus} -> {outdir}", flush=True)
    t0 = time.perf_counter()
    run_pinned(tasks, parse_cpus(args.cpus), log=lambda s: print(s, flush=True))
    rows = []
    for job in jobs:
        fa = outdir / ca["label"] / f"{job_name(job)}.jsonl"
        fb = outdir / cb["label"] / f"{job_name(job)}.jsonl"
        if not fa.is_file() or not fb.is_file():
            res = {"status": "error", "a_error": "missing", "b_error": "missing"}
        else:
            ta, tb = load_traj(fa), load_traj(fb)
            res = diff_trajs(ta, tb)
            ign = sorted(set((ta["header"] or {}).get("sets_ignored", []))
                         | set((tb["header"] or {}).get("sets_ignored", [])))
            res["sets_ignored"] = ign
        rows.append({**job, "result": res})
    # Within each configuration: a variant against its reference variant (same case, seed and
    # settings; e.g. resume-at-K against the uninterrupted run).
    within = []
    names = {job_name(j) for j in jobs}
    for job, ref in [(j, r) for j in jobs for r in (
            [j["compare_to"]] if isinstance(j.get("compare_to"), str) else (j.get("compare_to") or []))]:
        ref_name = f"{job['case']}__{ref}__s{job['seed']}"
        if ref_name not in names:
            continue
        for c in (ca, cb):
            fv = outdir / c["label"] / f"{job_name(job)}.jsonl"
            fr = outdir / c["label"] / f"{ref_name}.jsonl"
            if fv.is_file() and fr.is_file():
                res = diff_trajs(load_traj(fr), load_traj(fv))
            else:
                res = {"status": "error", "a_error": "missing", "b_error": "missing"}
            within.append({"config": c["label"], "case": job["case"], "variant": job["variant"],
                           "reference": ref, "seed": job["seed"], "steps": job["steps"],
                           "result": res})
    summary = {"spec": str(args.spec), "a": ca, "b": cb, "outdir": str(outdir),
               "seconds": time.perf_counter() - t0, "rows": rows, "within": within}
    (outdir / f"matrix-{ca['label']}-vs-{cb['label']}.json").write_text(
        json.dumps(summary, indent=1, default=repr))
    print_matrix(summary)
    bad = [r for r in rows if r["result"]["status"] != "identical"]
    return 1 if bad else 0


def short_result(res: dict) -> str:
    st = res["status"]
    if st == "identical":
        extra = " RECORD-CHECK-FAIL" if res.get("record_check_failures") else ""
        return f"identical ({res['steps']} steps, {res['records']} rec){extra}"
    if st == "diverged":
        if res["step"] == "final":
            return f"final differs: {','.join(res['fields'])}"
        tag = ""
        if res.get("hash_only"):
            obs = res.get("observable_step")
            tag = (" hash-only, observable: none" if obs is None else
                   f" hash-only, observable@{obs} [{','.join(res['observable_fields'])}]")
        return f"DIVERGED@{res['step']} [{','.join(res['fields'])}]{tag}"
    if st == "short":
        return f"short {res['a_steps']}/{res['b_steps']}"
    return f"ERROR a={str(res.get('a_error'))[:60]} b={str(res.get('b_error'))[:60]}"


def print_matrix(summary: dict) -> None:
    print(f"\nA = {summary['a']['label']} ({summary['a']['pkg']} {summary['a']['set']} "
          f"{summary['a']['env']})\nB = {summary['b']['label']} ({summary['b']['pkg']} "
          f"{summary['b']['set']} {summary['b']['env']})\n")
    print(f"{'case':<26} {'variant':<12} {'seed':>4} {'steps':>6}  result")
    n_id = 0
    for r in summary["rows"]:
        if r["result"]["status"] == "identical":
            n_id += 1
        exp = "" if r.get("expect", "identical") == "identical" else f"  (expect {r['expect']})"
        print(f"{r['case']:<26} {r['variant']:<12} {r['seed']:>4} {r['steps']:>6}  "
              f"{short_result(r['result'])}{exp}")
    print(f"\n{n_id}/{len(summary['rows'])} identical")
    ign = sorted({s for r in summary["rows"] for s in r["result"].get("sets_ignored", [])})
    if ign:
        print(f"--set ignored by a package that lacks the key: {ign}")
    within = summary.get("within") or []
    if within:
        print("\nWithin each configuration: variant vs its reference run (same seed):")
        print(f"{'config':<10} {'case':<26} {'variant':<16} {'vs':<10} {'seed':>4}  result")
        for r in within:
            print(f"{r['config']:<10} {r['case']:<26} {r['variant']:<16} {r['reference']:<10} "
                  f"{r['seed']:>4}  {short_result(r['result'])}")


def cmd_show(args) -> int:
    summary = json.loads(Path(args.summary).read_text())
    print_matrix(summary)
    if args.details:
        for r in summary["rows"]:
            if r["result"]["status"] != "identical":
                print(f"\n== {r['case']} {r['variant']} s{r['seed']}")
                print(describe(r["result"]))
    return 0


# ============================================================================================
def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="traj.py", description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)

    r = sub.add_parser("record", help="record one engine trajectory (one package per process)")
    r.add_argument("--pkg", required=True, help="xorflux (v8) or xorflux9")
    r.add_argument("--map", required=True)
    r.add_argument("--depth-cap", help="real depth cap (omit or 'none' for uncapped)")
    r.add_argument("--objective", default="gates")
    r.add_argument("--seed-circuit", help="target (default: the map's seeds), root, "
                   "root:NAME or a circuit JSON path")
    r.add_argument("--seed", type=int, required=True, help="campaign seed (quick --seed)")
    r.add_argument("--steps", type=int, required=True)
    r.add_argument("--set", action="append", default=[], metavar="KEY=VALUE")
    r.add_argument("--stride", type=int, default=1, help="steps between state digests")
    r.add_argument("--deep-stride", type=int, default=200,
                   help="steps between move-memory/archive digests")
    r.add_argument("--resume-at", type=int, help="checkpoint after step K, resume a new "
                   "engine from the JSON checkpoint (production path) and continue")
    r.add_argument("--checkpoint-at", type=int, help="checkpoint after step K in-process (no "
                   "resume): isolates the checkpoint's own side effects")
    r.add_argument("--keep-wall-timers", action="store_true",
                   help="do not zero restart.stall_seconds / root_seconds")
    r.add_argument("--out", required=True)
    r.add_argument("--workdir", help="run directory for the quick plan (default OUT.run)")
    r.add_argument("--keep-run", action="store_true", help="keep the run directory")
    r.add_argument("--label", default=None)
    r.set_defaults(func=cmd_record)

    d = sub.add_parser("diff", help="first divergence of two recordings")
    d.add_argument("a")
    d.add_argument("b")
    d.add_argument("--context", type=int, default=3)
    d.add_argument("--json", action="store_true")
    d.set_defaults(func=cmd_diff)

    m = sub.add_parser("matrix", help="run a spec for two engine configurations and compare")
    m.add_argument("spec")
    m.add_argument("--a", required=True, help="e.g. pkg=xorflux")
    m.add_argument("--b", required=True, help="e.g. pkg=xorflux9,set=engine.backend=python")
    m.add_argument("--cpus", default="12-17", help="CPUs to pin jobs to (one job per CPU)")
    m.add_argument("--out", help="output directory (default /tmp/bench9/traj/SPEC)")
    m.add_argument("--only", action="append", help="substring filter on case__variant__sN")
    m.add_argument("--reuse", action="store_true", help="skip recordings that already exist")
    m.set_defaults(func=cmd_matrix)

    s = sub.add_parser("show", help="print a saved matrix summary")
    s.add_argument("summary")
    s.add_argument("--details", action="store_true")
    s.set_defaults(func=cmd_show)

    args = p.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
