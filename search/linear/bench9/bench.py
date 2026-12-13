#!/usr/bin/env python3
"""Benchmark harness: verified improvements per CPU-hour, v8 (``xorflux``) vs v9 (``xorflux9``).

The question is not iterations per second but how fast and how far each engine gets in the
production configuration (``scheduler.cost = seconds``, wall-clock restart timers on), across
maps, depth caps, starts and budgets, with every counted result re-verified independently.

Commands
--------
``run SPEC.toml --out DIR``  run every (case, engine, repetition).  ``quick`` cases: one
    single-worker ``python3 search/linear/<pkg> quick ...`` subprocess per run (the real code
    path), each pinned to its own CPU with ``taskset``, at most ``--parallel`` at a time,
    engines interleaved so both see the same machine; CPU seconds measured with ``wait4``.
    ``campaign`` cases: the real coordinator (``<pkg> run``) with W workers pinned to the CPU
    set, engines alternating, then ``<pkg> verify DIR``.  Existing finished runs are kept
    (re-running ``run`` resumes a partly done benchmark).
``collect DIR``  parse every run directory into ``DIR/summary/...json`` (``report`` calls it).
``report DIR``   ``DIR/report.md`` + ``DIR/report.json``: per case and engine the final bests,
    runs reaching each gate count, CPU-time to thresholds, paired wins/ties/losses with a
    sign test, an exact rank-sum (Mann-Whitney) test, improvements per CPU-hour, proposals per
    CPU-second and the search's own distribution (move mix, acceptance, restarts).

Verification: every record of every run is re-checked by ``circuits/check.py`` (the
repository's independent checker, via ``circuits/add.py``'s NCFF writer).  The final best and
the improvement curve of a run use only records that pass.

Spec format: see ``specs/smoke.toml``.  ``--engine label=X,pkg=Y,set=K=V`` (repeatable)
replaces the spec's engines, e.g. to benchmark v8 against itself.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import shutil
import statistics
import subprocess
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import traj  # noqa: E402  (independent_check, run_pinned, parse_cpus)

LINEAR = traj.LINEAR
REPO = traj.REPO
CIRCUITS = traj.CIRCUITS


# ============================================================================================
# spec
# ============================================================================================
def parse_engine(text: str) -> dict:
    cfg = traj.parse_config(text)
    return {"label": cfg["label"], "pkg": cfg["pkg"], "set": cfg["set"], "env": cfg["env"],
            "root": cfg.get("root")}


def load_bench_spec(path, engines_override=None) -> dict:
    spec = traj.load_spec(path)
    bench = spec.get("bench", {})
    engines = [parse_engine(e) for e in engines_override] if engines_override else [
        {"label": e["label"], "pkg": e["pkg"], "set": list(e.get("set", [])),
         "env": dict(e.get("env", {})), "root": e.get("root")} for e in spec.get("engine", [])]
    if len(engines) < 1:
        raise SystemExit("spec needs at least one [[engine]] (or --engine)")
    labels = [e["label"] for e in engines]
    if len(set(labels)) != len(labels):
        raise SystemExit(f"engine labels must differ: {labels}")
    cases = []
    for c in spec.get("case", []):
        case = {"mode": "quick", "objective": "gates", "start": "target",
                "reps": bench.get("reps", 3), "set": [], **c}
        case["set"] = list(bench.get("set", [])) + list(c.get("set", []))
        cases.append(case)
    return {"bench": bench, "engines": engines, "cases": cases, "path": str(path)}


def pkg_path(engine) -> Path:
    """The engine's package directory: search/linear/<pkg>, or <root>/<pkg> when the engine
    names a root (a frozen copy laid out as <snap>/search/linear/<pkg>, with <snap>/circuits and
    <snap>/search/linear/seeds linked to the repository's, so later edits do not leak in)."""
    root = engine.get("root")
    return (Path(root) if root else LINEAR) / engine["pkg"]


def _known_keys(pkg: str, root=None) -> set[str]:
    code = ("import json,sys; sys.path.insert(0, sys.argv[1]); "
            f"from {pkg}.config.registry import schema; print(json.dumps(sorted(schema().knobs)))")
    out = subprocess.run([sys.executable, "-c", code, str(root or LINEAR)], capture_output=True,
                         text=True, check=True).stdout
    return set(json.loads(out))


def _filter_sets(sets, known):
    applied = [s for s in sets if s.split("=", 1)[0].strip() in known]
    ignored = [s for s in sets if s.split("=", 1)[0].strip() not in known]
    return applied, ignored


def _start_arg(start: str) -> str:
    if start in ("target", "root") or start.startswith("root:"):
        return start
    return traj.resolve_path(start)


# ============================================================================================
# run
# ============================================================================================
def quick_cmd(case, engine, seed, out_dir, sets) -> list[str]:
    cmd = [sys.executable, str(pkg_path(engine)), "quick", case["map"],
           "--seconds", str(case["seconds"]), "--seed", str(seed), "--out", str(out_dir),
           "--objective", case.get("objective", "gates"), "--seeds", _start_arg(case["start"])]
    if case.get("cap") is not None and str(case["cap"]).lower() != "none":
        cmd += ["--depth-cap", str(int(case["cap"]))]
    for s in sets:
        cmd += ["--set", s]
    return cmd


def campaign_toml(case, seed) -> str:
    def v(x):
        return json.dumps(x)
    lines = ["[campaign]", f"name = {v('bench-' + case['name'])}", f"seed = {int(seed)}",
             f"duration = {int(case['seconds'])}", 'profiles = ["default"]',
             f"sharing = {v(case.get('sharing', 'pull'))}", ""]
    for g in case["workers"]:
        lines += ["[[workers]]", f"name = {v(g['name'])}", f"target = {v(case['map'])}",
                  f"count = {int(g.get('count', 1))}", f"objective = {v(case.get('objective', 'gates'))}"]
        cap = g.get("depth_cap", case.get("cap"))
        lines.append(f"depth_cap = {v('none' if cap is None else cap)}")
        seeds = [_start_arg(s) for s in g.get("seeds", [case.get("start", "target")])]
        lines.append(f"seeds = {v(seeds)}")
        lines.append("")
    return "\n".join(lines)


def run_dir_of(out: Path, case, engine, rep) -> Path:
    return out / "runs" / case["name"] / engine["label"] / f"r{rep:02d}"


def cmd_run(args) -> int:
    spec = load_bench_spec(args.spec, args.engine)
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    cpus = traj.parse_cpus(args.cpus or spec["bench"].get("cpus", "12-17"))
    parallel = min(args.parallel or spec["bench"].get("parallel", len(cpus)), len(cpus))
    cpus = cpus[:parallel]
    seed_base = int(spec["bench"].get("seed_base", 1000))
    known = {e["pkg"]: _known_keys(e["pkg"], e.get("root")) for e in spec["engines"]}
    (out / "spec.json").write_text(json.dumps({**spec, "cpus": cpus, "argv": sys.argv},
                                              indent=1))
    cases = [c for c in spec["cases"] if not args.only or any(o in c["name"] for o in args.only)]

    # ---- quick cases: one task per (rep, case, engine), engines interleaved ---------------
    tasks, metas = [], {}
    max_reps = max([c["reps"] for c in cases] or [0])
    for rep in range(max_reps):
        for case in cases:
            if case["mode"] != "quick" or rep >= case["reps"]:
                continue
            for engine in spec["engines"]:
                rd = run_dir_of(out, case, engine, rep)
                meta_path = rd.with_suffix(".meta.json")
                if meta_path.is_file() and json.loads(meta_path.read_text()).get("rc") == 0:
                    continue
                if rd.exists():
                    shutil.rmtree(rd)
                rd.parent.mkdir(parents=True, exist_ok=True)
                seed = seed_base + rep
                applied, ignored = _filter_sets(case["set"] + engine["set"], known[engine["pkg"]])
                cmd = quick_cmd(case, engine, seed, rd, applied)
                name = f"{case['name']}/{engine['label']}/r{rep:02d}"
                metas[name] = {"case": case["name"], "engine": engine["label"],
                               "pkg": engine["pkg"], "rep": rep, "seed": seed, "cmd": cmd,
                               "sets_applied": applied, "sets_ignored": ignored,
                               "budget_s": case["seconds"], "meta_path": str(meta_path),
                               "run_dir": str(rd)}
                tasks.append((name, cmd, engine["env"], rd.with_suffix(".log")))
    if tasks:
        est = sum(float(metas[t[0]]["budget_s"]) for t in tasks) / len(cpus)
        print(f"{len(tasks)} quick runs on CPUs {cpus}; about {est / 60:.1f} min", flush=True)
        t_load = os.getloadavg()

        def log(s):
            print(s, flush=True)
        started = time.time()
        res = traj.run_pinned(tasks, cpus, log=log)
        for name, (rc, cpu_s, wall_s) in res.items():
            m = metas[name]
            m.update(rc=rc, cpu_s=cpu_s, wall_s=wall_s, loadavg_start=t_load,
                     loadavg_end=os.getloadavg(), batch_started=started)
            Path(m.pop("meta_path")).write_text(json.dumps(m, indent=1))

    # ---- campaign cases: sequential, engines alternating ----------------------------------
    for case in cases:
        if case["mode"] != "campaign":
            continue
        for rep in range(case["reps"]):
            for engine in spec["engines"]:
                rd = run_dir_of(out, case, engine, rep)
                meta_path = rd.with_suffix(".meta.json")
                if meta_path.is_file() and json.loads(meta_path.read_text()).get("rc") == 0:
                    continue
                if rd.exists():
                    shutil.rmtree(rd)
                rd.parent.mkdir(parents=True, exist_ok=True)
                seed = seed_base + rep
                toml_path = rd.with_suffix(".campaign.toml")
                toml_path.write_text(campaign_toml(case, seed))
                sets = case["set"] + engine["set"]
                if "campaign.pin_cpus" in known[engine["pkg"]]:
                    sets = sets + ["campaign.pin_cpus=true"]
                applied, ignored = _filter_sets(sets, known[engine["pkg"]])
                cmd = ["taskset", "-c", ",".join(map(str, cpus)), sys.executable,
                       str(pkg_path(engine)), "run", str(toml_path), "--out", str(rd),
                       "--seconds", str(case["seconds"])]
                for s in applied:
                    cmd += ["--set", s]
                print(f"campaign {case['name']} {engine['label']} r{rep:02d}: {case['seconds']} s "
                      f"on {len(cpus)} CPUs", flush=True)
                t0 = time.perf_counter()
                with open(rd.with_suffix(".log"), "w") as fh:
                    proc = subprocess.Popen(cmd, stdout=fh, stderr=subprocess.STDOUT, cwd=str(REPO),
                                            env={**os.environ, **engine["env"]})
                    _, status, ru = os.wait4(proc.pid, 0)
                    proc.returncode = os.waitstatus_to_exitcode(status)
                wall = time.perf_counter() - t0
                ver = subprocess.run([sys.executable, str(pkg_path(engine)), "verify", str(rd)],
                                     capture_output=True, text=True, cwd=str(REPO))
                meta = {"case": case["name"], "engine": engine["label"], "pkg": engine["pkg"],
                        "rep": rep, "seed": seed, "cmd": cmd, "rc": proc.returncode,
                        "cpu_s": ru.ru_utime + ru.ru_stime, "wall_s": wall,
                        "sets_applied": applied, "sets_ignored": ignored,
                        "budget_s": case["seconds"], "verify_rc": ver.returncode,
                        "verify_tail": (ver.stdout + ver.stderr)[-3000:], "run_dir": str(rd)}
                meta_path.write_text(json.dumps(meta, indent=1))
                print(f"  rc={proc.returncode} verify rc={ver.returncode} cpu={meta['cpu_s']:.0f}s",
                      flush=True)
    collect(out, spec)
    return 0


# ============================================================================================
# collect
# ============================================================================================
def read_events(worker_dir: Path) -> list[dict]:
    segs = sorted(worker_dir.glob("events-*.jsonl")) + [worker_dir / "events.jsonl"]
    events = []
    for seg in segs:
        if not seg.is_file():
            continue
        with open(seg, encoding="utf-8") as fh:
            for raw in fh:
                try:
                    events.append(json.loads(raw))
                except ValueError:
                    pass
    return events


def read_jsonl(path: Path) -> list[dict]:
    if not path.is_file():
        return []
    out = []
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            try:
                out.append(json.loads(raw))
            except ValueError:
                pass
    return out


class CpuClock:
    """Process CPU seconds as a function of the worker's clock ``t`` (piecewise linear through
    the start event, every epoch and the stop event)."""

    def __init__(self, events):
        pts = []
        cum = 0.0
        for e in events:
            if e.get("ev") == "start":
                pts.append((e["t"], 0.0))
            elif e.get("ev") == "epoch" and e.get("cpu_s") is not None:
                cum += e["cpu_s"]
                pts.append((e["t"], cum))
            elif e.get("ev") == "stop" and e.get("cpu_s") is not None:
                pts.append((e["t"], e["cpu_s"]))
        pts.sort()
        self.pts = pts or [(0.0, 0.0)]

    def __call__(self, t: float) -> float:
        pts = self.pts
        if t <= pts[0][0]:
            return 0.0
        for (t0, c0), (t1, c1) in zip(pts, pts[1:]):
            if t <= t1:
                return c0 + (c1 - c0) * ((t - t0) / (t1 - t0) if t1 > t0 else 1.0)
        return pts[-1][1] + (t - pts[-1][0])           # past the last point: 1 CPU-s per s


def collect_worker(worker_dir: Path, run_dir: Path, cap, matrix: Path | None) -> dict:
    events = read_events(worker_dir)
    clock = CpuClock(events)
    s = {"worker": worker_dir.name, "cap": cap, "error": None}
    err = worker_dir / "error.json"
    if err.is_file():
        e = json.loads(err.read_text())
        s["error"] = f"{e.get('type')}: {e.get('message')}"
    stop = next((e for e in reversed(events) if e.get("ev") == "stop"), None)
    s["stop_reason"] = stop and stop.get("reason")
    s["cpu_s"] = stop and stop.get("cpu_s")
    s["wall_s"] = stop and stop.get("wall_s")
    totals = (stop or {}).get("totals") or {}
    s["moves"] = totals
    s["proposals"] = sum(v.get("proposals", 0) for v in totals.values())
    # improvements (worker-best kinds) and restarts
    imps = [e for e in events if e.get("ev") == "improve"]
    s["improve_by_kind"] = dict(Counter(e.get("kind") for e in imps))
    s["improve_by_move"] = dict(Counter(e.get("move") for e in imps
                                        if e.get("kind") in ("gates", "depth")))
    s["improvements_verified"] = sum(1 for e in imps if e.get("kind") in ("gates", "depth")
                                     and e.get("verified") is not False)
    rs = [e for e in events if e.get("ev") == "restart"]
    s["restarts"] = len(rs)
    s["restart_reason"] = dict(Counter(e.get("reason") for e in rs))
    s["restart_source"] = dict(Counter(e.get("source") for e in rs))
    s["seed_repair"] = [e.get("ev") for e in events if e.get("ev") in
                        ("seed_repaired", "seed_repair_failed", "seed_rejected")]
    s["verify_fail_events"] = sum(1 for e in events if e.get("ev") == "verify_fail")
    s["warnings"] = dict(Counter(e.get("kind") for e in events if e.get("ev") == "warn"))
    # records: independently re-verified
    recs = read_jsonl(worker_dir / "records.jsonl")
    checked, fails = [], []
    for r in recs:
        if "path" not in r:
            continue
        path = run_dir / r["path"]
        verdict = traj.independent_check(path, matrix, r["gates"], r["depth"]) if (
            matrix is not None and path.is_file()) else "not checked"
        ok = verdict is None
        if not ok:
            fails.append({"path": r["path"], "reason": verdict})
        checked.append({"gates": r["gates"], "depth": r["depth"], "kind": r.get("kind"),
                        "t": r.get("t") or 0.0, "ok": ok, "move": r.get("move")})
    s["records"] = len(checked)
    s["record_check_failures"] = fails
    feasible = [r for r in checked if r["ok"] and (cap is None or r["depth"] <= cap)]
    seed = next((r for r in checked if r["kind"] == "seed"), None)
    s["seed_point"] = None if seed is None else [seed["gates"], seed["depth"]]
    first = min(checked, key=lambda r: r["t"]) if checked else None
    s["start_point"] = None if first is None else [first["gates"], first["depth"]]
    curve, best = [], None
    for r in sorted(feasible, key=lambda r: r["t"]):
        key = (r["gates"], r["depth"])
        if best is None or key < best:
            best = key
            curve.append([round(r["t"], 3), round(clock(r["t"]), 3), r["gates"], r["depth"],
                          r["kind"], r["move"]])
    s["curve"] = curve                     # [t, cpu, gates, depth, kind, move]
    s["best"] = None if best is None else list(best)
    pts = sorted({(r["gates"], r["depth"]) for r in checked if r["ok"]})
    s["frontier"] = [list(p) for p in pts
                     if not any(q[0] <= p[0] and q[1] <= p[1] and q != p for q in pts)]
    return s


def matrix_of(name: str) -> Path | None:
    return traj.map_matrix_path(name)


def collect_run(meta: dict, case: dict) -> dict:
    rd = Path(meta["run_dir"])
    matrix = matrix_of(case["map"])
    summary = {"case": case["name"], "engine": meta["engine"], "rep": meta["rep"],
               "seed": meta["seed"], "rc": meta.get("rc"), "cpu_total_s": meta.get("cpu_s"),
               "wall_total_s": meta.get("wall_s"), "budget_s": meta.get("budget_s"),
               "sets_ignored": meta.get("sets_ignored", [])}
    if case["mode"] == "quick":
        wdirs = sorted((rd / "workers").glob("*")) if (rd / "workers").is_dir() else []
        if not wdirs:
            summary["error"] = "no worker directory"
            return summary
        w = collect_worker(wdirs[0], rd, case.get("cap"), matrix)
        summary.update(w)
        summary["groups"] = None
        return summary
    # campaign: one entry per group, merged over its workers
    plan = json.loads((rd / "plan.json").read_text()) if (rd / "plan.json").is_file() else {}
    summary["verify_rc"] = meta.get("verify_rc")
    groups = defaultdict(list)
    for spec in plan.get("workers", []):
        wd = rd / "workers" / spec["id"]
        if wd.is_dir():
            groups[spec["group"]].append(collect_worker(wd, rd, spec.get("depth_cap"), matrix))
    out = {}
    for g, ws in groups.items():
        allc = sorted((p for w in ws for p in w["curve"]), key=lambda p: p[0])
        curve, best = [], None
        for p in allc:
            if best is None or (p[2], p[3]) < best:
                best = (p[2], p[3])
                curve.append(p)
        mv = defaultdict(lambda: defaultdict(float))
        for w in ws:
            for m, c in (w["moves"] or {}).items():
                for k, v in c.items():
                    mv[m][k] += v
        out[g] = {"workers": len(ws), "cap": ws[0]["cap"], "best": None if best is None else list(best),
                  "curve": curve, "proposals": sum(w["proposals"] for w in ws),
                  "cpu_s": sum(w["cpu_s"] or 0 for w in ws),
                  "improvements_verified": sum(w["improvements_verified"] for w in ws),
                  "restarts": sum(w["restarts"] for w in ws),
                  "restart_reason": dict(sum((Counter(w["restart_reason"]) for w in ws), Counter())),
                  "restart_source": dict(sum((Counter(w["restart_source"]) for w in ws), Counter())),
                  "records": sum(w["records"] for w in ws),
                  "record_check_failures": [f for w in ws for f in w["record_check_failures"]],
                  "errors": [w["error"] for w in ws if w["error"]],
                  "moves": {m: dict(c) for m, c in mv.items()},
                  "seed_point": next((w["seed_point"] for w in ws if w["seed_point"]), None),
                  "start_point": min((w["start_point"] for w in ws if w["start_point"]), default=None)}
    summary["groups"] = out
    return summary


def collect(out: Path, spec: dict | None = None) -> list[dict]:
    out = Path(out)
    if spec is None:
        spec = json.loads((out / "spec.json").read_text())
    cases = {c["name"]: c for c in spec["cases"]}
    sums = []
    for meta_path in sorted((out / "runs").glob("*/*/r*.meta.json")):
        meta = json.loads(meta_path.read_text())
        case = cases.get(meta["case"])
        if case is None:
            continue
        dest = out / "summary" / meta["case"] / meta["engine"] / (meta_path.name.replace(".meta", ""))
        if dest.is_file() and dest.stat().st_mtime >= meta_path.stat().st_mtime:
            sums.append(json.loads(dest.read_text()))
            continue
        s = collect_run(meta, case)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(json.dumps(s))
        sums.append(s)
    return sums


# ============================================================================================
# statistics (stdlib)
# ============================================================================================
def binom_two_sided(k: int, n: int) -> float:
    """Two-sided sign-test p-value: P(X <= min(k, n-k)) * 2 for X ~ Bin(n, 1/2)."""
    if n == 0:
        return 1.0
    m = min(k, n - k)
    p = sum(math.comb(n, i) for i in range(m + 1)) / 2 ** n
    return min(1.0, 2 * p)


def midranks(values):
    order = sorted(range(len(values)), key=lambda i: values[i])
    ranks = [0.0] * len(values)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and values[order[j + 1]] == values[order[i]]:
            j += 1
        r = (i + j) / 2 + 1
        for k in range(i, j + 1):
            ranks[order[k]] = r
        i = j + 1
    return ranks


def rank_sum_test(a, b) -> dict:
    """Two-sided Mann-Whitney / Wilcoxon rank-sum test of ``a`` vs ``b`` (any sortable values,
    lower = better).  Exact permutation distribution of the rank sum with midranks for ties
    when len(a)+len(b) <= 60, else the normal approximation with tie correction.  Also the
    Vargha-Delaney A = P(a better than b) + P(tie)/2."""
    na, nb = len(a), len(b)
    if na == 0 or nb == 0:
        return {"p": None, "A": None, "method": "n/a"}
    better = sum(1 for x in a for y in b if x < y)
    ties = sum(1 for x in a for y in b if x == y)
    A = (better + 0.5 * ties) / (na * nb)
    ranks = midranks(list(a) + list(b))
    r2 = [int(round(2 * r)) for r in ranks]          # doubled midranks are integers
    wa = sum(r2[:na])
    n = na + nb
    mean = na * (n + 1)                              # doubled
    if all(x == r2[0] for x in r2):
        return {"p": 1.0, "A": A, "method": "all tied"}
    if n <= 60:
        total = sum(r2)
        dp = [dict() for _ in range(na + 1)]
        dp[0][0] = 1
        for r in r2:
            for k in range(min(na, n) - 1, -1, -1):
                row, nxt = dp[k], dp[k + 1]
                for s, c in row.items():
                    nxt[s + r] = nxt.get(s + r, 0) + c
        dist = dp[na]
        tot = sum(dist.values())
        obs = abs(wa - mean)
        p = sum(c for s, c in dist.items() if abs(s - mean) >= obs - 1e-9) / tot
        del total
        return {"p": min(1.0, p), "A": A, "method": "exact"}
    # normal approximation (undoubled)
    W = wa / 2
    mu = na * (n + 1) / 2
    counts = Counter(ranks)
    tie = sum(t ** 3 - t for t in counts.values())
    var = na * nb / 12 * ((n + 1) - tie / (n * (n - 1)))
    z = (abs(W - mu) - 0.5) / math.sqrt(var) if var > 0 else 0.0
    p = math.erfc(z / math.sqrt(2))
    return {"p": min(1.0, p), "A": A, "method": "normal"}


def median(xs):
    xs = [x for x in xs if x is not None]
    return statistics.median(xs) if xs else None


def censored_median(times):
    """Median of times where None = not reached (larger than everything)."""
    if not times:
        return None
    vals = sorted(times, key=lambda x: math.inf if x is None else x)
    n = len(vals)
    lo, hi = vals[(n - 1) // 2], vals[n // 2]
    if lo is None or hi is None:
        return None                                  # median not reached
    return (lo + hi) / 2


# ============================================================================================
# report
# ============================================================================================
def best_known(map_name: str, cap) -> int | None:
    best = None
    d = CIRCUITS / map_name
    for p in d.glob(f"{map_name}-xor*-depth*.circ.txt"):
        m = re.search(r"-xor(\d+)-depth(\d+)\.circ\.txt$", p.name)
        if m and (cap is None or int(m.group(2)) <= int(cap)):
            g = int(m.group(1))
            best = g if best is None else min(best, g)
    return best


def nist_best(map_name: str, cap) -> int | None:
    best = None
    for p in (LINEAR / "seeds" / map_name).glob("nist-g*-d*.json"):
        m = re.match(r"nist-g(\d+)-d(\d+)\.json$", p.name)
        if m and (cap is None or int(m.group(2)) <= int(cap)):
            g = int(m.group(1))
            best = g if best is None else min(best, g)
    return best


def _units(cases, sums):
    """(unit name, case, cap, {engine: [run dicts]}): a quick case, or one group of a
    campaign case (run dicts then are the merged group summaries)."""
    units = []
    by_case = defaultdict(lambda: defaultdict(list))
    for s in sums:
        by_case[s["case"]][s["engine"]].append(s)
    for case in cases:
        runs = by_case.get(case["name"])
        if not runs:
            continue
        if case["mode"] == "quick":
            units.append((case["name"], case, case.get("cap"),
                          {e: sorted(v, key=lambda r: r["rep"]) for e, v in runs.items()}))
        else:
            groups = sorted({g for v in runs.values() for r in v for g in (r.get("groups") or {})})
            for g in groups:
                per = {}
                for e, v in runs.items():
                    rows = []
                    for r in sorted(v, key=lambda r: r["rep"]):
                        gr = (r.get("groups") or {}).get(g)
                        if gr is None:
                            continue
                        rows.append({**gr, "rep": r["rep"], "rc": r.get("rc"),
                                     "error": "; ".join(gr["errors"]) or None,
                                     "verify_rc": r.get("verify_rc")})
                    per[e] = rows
                cap = next((r["cap"] for v in per.values() for r in v), case.get("cap"))
                grp = next((w for w in case.get("workers", []) if w.get("name") == g), {})
                gcase = {**case, "start": ", ".join(map(str, grp.get("seeds", []))) or "target",
                         "workers_in_group": grp.get("count")}
                units.append((f"{case['name']}/{g}", gcase, cap, per))
    return units


def time_to(run, gates):
    """CPU seconds until the run's verified feasible best reached <= gates (None: never)."""
    for t, cpu, g, d, *_ in run.get("curve") or []:
        if g <= gates:
            return cpu
    return None


def search_profile(runs) -> dict:
    """Pooled move mix, acceptance and restart rates of a list of runs."""
    mv = defaultdict(lambda: defaultdict(float))
    cpu = 0.0
    restarts = Counter()
    for r in runs:
        cpu += r.get("cpu_s") or 0.0
        for m, c in (r.get("moves") or {}).items():
            for k, v in c.items():
                mv[m][k] += v
        restarts.update(r.get("restart_reason") or {})
    P = sum(c["proposals"] for c in mv.values()) or 1
    C = sum(c["cpu_s"] for c in mv.values()) or 1e-9
    moves = {}
    for m, c in sorted(mv.items()):
        p = c["proposals"] or 1
        moves[m] = {"prop_share": c["proposals"] / P, "cpu_share": c["cpu_s"] / C,
                    "valid": c["valid"] / p, "accept": c["accepted"] / p,
                    "neutral": c["neutral"] / p, "uphill": c["uphill"] / p,
                    "improved_chain": int(c["improved_chain"]),
                    "improved_worker": int(c["improved_worker"]),
                    "ms_per_prop": 1000 * c["cpu_s"] / p}
    return {"moves": moves, "proposals": P, "cpu_s": cpu,
            "restarts_per_cpu_h": sum(restarts.values()) / (cpu / 3600) if cpu else None,
            "restart_reason": dict(restarts)}


def tv_distance(p: dict, q: dict) -> float:
    keys = set(p) | set(q)
    return 0.5 * sum(abs(p.get(k, 0.0) - q.get(k, 0.0)) for k in keys)


NO_FEASIBLE = (10 ** 9, 10 ** 9)      # rank of a completed run with no result within the cap


def analyse_unit(name, case, cap, per) -> dict:
    engines = list(per)
    u = {"unit": name, "map": case["map"], "cap": cap, "start": case.get("start"),
         "budget_s": case.get("seconds"), "mode": case["mode"], "engines": {}}
    known = best_known(case["map"], cap)
    nist = case.get("nist", nist_best(case["map"], cap))
    for e in engines:
        runs = per[e]
        ok = [r for r in runs if r.get("best") is not None]
        # Completed runs that never met the cap rank below every feasible result (they are
        # not dropped: dropping them would flatter the engine that fails more often).
        nofeas = [r for r in runs if r.get("best") is None and not r.get("error")
                  and r.get("rc") in (0, None)]
        finals = [tuple(r["best"]) for r in ok]
        ranked = finals + [NO_FEASIBLE] * len(nofeas)
        cpu = [r.get("cpu_s") or 0.0 for r in ok]
        imp_rate = [r["improvements_verified"] / (r["cpu_s"] / 3600) for r in ok if r.get("cpu_s")]
        pps = [r["proposals"] / r["cpu_s"] for r in ok if r.get("cpu_s")]
        gain = []
        for r in ok:
            # From the first point that met the cap: the start when it was feasible, else the
            # first verified record (a seed above the cap is repaired at a gate cost first).
            sp = r.get("seed_point") or r.get("start_point")
            if sp is not None and cap is not None and sp[1] is not None and sp[1] > cap:
                sp = None
            if sp is None and r.get("curve"):
                sp = r["curve"][0][2:4]
            if sp and r.get("cpu_s"):
                gain.append((sp[0] - r["best"][0]) / (r["cpu_s"] / 3600))
        u["engines"][e] = {
            "runs": len(runs), "ok": len(ok), "no_feasible": len(nofeas),
            "errors": [r.get("error") for r in runs if r.get("error")],
            "rc_nonzero": sum(1 for r in runs if r.get("rc") not in (0, None)),
            "finals": [f"{g}@{d}" for g, d in finals] + ["none"] * len(nofeas),
            "final_gates": [g for g, _ in finals],
            "median_gates": censored_median([g for g, _ in finals] + [None] * len(nofeas)),
            "min": min(finals) if finals else None, "max": max(finals) if finals else None,
            "cpu_s_median": median(cpu),
            "improvements_per_cpu_h": median(imp_rate),
            "gates_removed_per_cpu_h": median(gain),
            "proposals_per_cpu_s": median(pps),
            "restarts_median": median([r.get("restarts") for r in ok]),
            "records_median": median([r.get("records") for r in ok]),
            "record_check_failures": sum(len(r.get("record_check_failures") or []) for r in runs),
            "sets_ignored": sorted({s for r in runs for s in (r.get("sets_ignored") or [])}),
            "profile": search_profile(ok),
            "_finals": ranked,
            "_runs": ok,
            "_ranked_runs": ok + nofeas,
        }
    # reach table and thresholds
    allf = sorted({g for e in engines for g in u["engines"][e]["final_gates"]})
    u["reach"] = {e: {g: sum(1 for x in u["engines"][e]["final_gates"] if x <= g) for g in allf}
                  for e in engines}
    thr = {}
    meds = [u["engines"][e]["median_gates"] for e in engines if u["engines"][e]["median_gates"] is not None]
    if meds:
        thr["weaker median"] = int(math.floor(max(meds)))
    if nist is not None:
        thr["NIST"] = int(nist)
    if known is not None:
        thr["best known"] = int(known)
    for g in case.get("thresholds", []):
        thr[f"{g}"] = int(g)
    u["thresholds"] = {}
    for label, g in thr.items():
        row = {"gates": g}
        for e in engines:
            times = [time_to(r, g) for r in u["engines"][e]["_ranked_runs"]]
            row[e] = {"reached": sum(1 for t in times if t is not None), "of": len(times),
                      "median_cpu_s": censored_median(times),
                      "times": [None if t is None else round(t, 1) for t in times]}
        u["thresholds"][label] = row
    # pairwise comparisons
    u["pairs"] = []
    for i in range(len(engines)):
        for j in range(i + 1, len(engines)):
            a, b = engines[i], engines[j]
            ra = {r["rep"]: tuple(r["best"] or NO_FEASIBLE) for r in u["engines"][a]["_ranked_runs"]}
            rb = {r["rep"]: tuple(r["best"] or NO_FEASIBLE) for r in u["engines"][b]["_ranked_runs"]}
            reps = sorted(set(ra) & set(rb))
            w = sum(1 for k in reps if ra[k] < rb[k])
            l = sum(1 for k in reps if ra[k] > rb[k])
            t = len(reps) - w - l
            rs = rank_sum_test(u["engines"][a]["_finals"], u["engines"][b]["_finals"])
            pa, pb = u["engines"][a]["profile"], u["engines"][b]["profile"]
            mix_p = {m: v["prop_share"] for m, v in pa["moves"].items()}
            mix_q = {m: v["prop_share"] for m, v in pb["moves"].items()}
            cpu_p = {m: v["cpu_share"] for m, v in pa["moves"].items()}
            cpu_q = {m: v["cpu_share"] for m, v in pb["moves"].items()}
            acc = {m: (pa["moves"].get(m, {}).get("accept"), pb["moves"].get(m, {}).get("accept"))
                   for m in sorted(set(pa["moves"]) | set(pb["moves"]))}
            u["pairs"].append({"a": a, "b": b, "paired_reps": len(reps), "wins": w, "ties": t,
                               "losses": l, "sign_p": binom_two_sided(w, w + l),
                               "ranksum_p": rs["p"], "A12": rs["A"], "ranksum_method": rs["method"],
                               "tv_move_mix": tv_distance(mix_p, mix_q),
                               "tv_cpu_mix": tv_distance(cpu_p, cpu_q),
                               "acceptance": acc})
    for e in engines:
        u["engines"][e].pop("_runs")
        u["engines"][e].pop("_ranked_runs")
        u["engines"][e]["_finals"] = [None if f == NO_FEASIBLE else list(f)
                                      for f in u["engines"][e]["_finals"]]
    return u


def fmt(x, nd=1):
    if x is None:
        return "-"
    if isinstance(x, float):
        return f"{x:.{nd}f}"
    return str(x)


def render_md(units, spec, out) -> str:
    L = [f"# Benchmark report: {Path(spec.get('path', '')).name}", "",
         f"Run directory: `{out}`. Engines: " + ", ".join(
             f"`{e['label']}` = {e['pkg']} {' '.join(e['set'])}".strip() for e in spec["engines"]),
         "", "Every final best below is a record that `circuits/check.py` re-verified. CPU = "
         "process CPU seconds of the search (recorder clock, interpolated between epochs); "
         "ties in the rank-sum test are midranked; A12 = P(row engine better) + P(tie)/2. "
         "`runs` = runs with a feasible result / runs; `none` = a completed run that found "
         "nothing within the cap (ranked below every feasible result, counted as not reaching "
         "any threshold; per-run rates exclude it).", ""]
    for u in units:
        engines = list(u["engines"])
        L += [f"## {u['unit']}", "",
              f"map `{u['map']}`, cap {u['cap']}, start `{u['start']}`, budget {u['budget_s']} s, "
              f"mode {u['mode']}", ""]
        L += ["| engine | runs | final bests | median gates | min | max | improv./CPU-h | "
              "gates removed/CPU-h | proposals/CPU-s | restarts (median) | records (median) | "
              "check failures |", "|---|---|---|---|---|---|---|---|---|---|---|---|"]
        for e in engines:
            x = u["engines"][e]
            mn = f"{x['min'][0]}@{x['min'][1]}" if x["min"] else "-"
            mx = f"{x['max'][0]}@{x['max'][1]}" if x["max"] else "-"
            L.append(f"| {e} | {x['ok']}/{x['runs']} | {' '.join(x['finals'])} | "
                     f"{fmt(x['median_gates'])} | {mn} | {mx} | {fmt(x['improvements_per_cpu_h'], 0)} | "
                     f"{fmt(x['gates_removed_per_cpu_h'], 0)} | {fmt(x['proposals_per_cpu_s'], 0)} | "
                     f"{fmt(x['restarts_median'])} | {fmt(x['records_median'])} | "
                     f"{x['record_check_failures']} |")
            if x["errors"]:
                L.append(f"|  | errors: {'; '.join(map(str, x['errors']))[:300]} |||||||||||")
        L.append("")
        gs = sorted({g for e in engines for g in u["reach"][e]})
        if gs:
            L += ["Runs whose final best has at most G gates:", "",
                  "| engine | " + " | ".join(f"≤{g}" for g in gs) + " |",
                  "|---|" + "---|" * len(gs)]
            for e in engines:
                L.append(f"| {e} | " + " | ".join(str(u["reach"][e][g]) for g in gs) + " |")
            L.append("")
        if u["thresholds"]:
            L += ["CPU seconds to reach a threshold (median over runs; `>` = fewer than half "
                  "reached it):", "",
                  "| threshold | gates | " + " | ".join(f"{e} reached | {e} median CPU-s" for e in engines) + " |",
                  "|---|---|" + "---|---|" * len(engines)]
            for label, row in u["thresholds"].items():
                cells = []
                for e in engines:
                    r = row[e]
                    med = r["median_cpu_s"]
                    cells += [f"{r['reached']}/{r['of']}",
                              fmt(med) if med is not None else f">{u['budget_s']}"]
                L.append(f"| {label} | {row['gates']} | " + " | ".join(cells) + " |")
            L.append("")
        for p in u["pairs"]:
            L += [f"**{p['a']} vs {p['b']}**: paired by seed {p['wins']} wins / {p['ties']} ties / "
                  f"{p['losses']} losses (sign test p = {fmt(p['sign_p'], 3)}); rank-sum p = "
                  f"{fmt(p['ranksum_p'], 3)} ({p['ranksum_method']}), A12 = {fmt(p['A12'], 2)}; "
                  f"move-mix TV distance {fmt(p['tv_move_mix'], 3)} (proposals), "
                  f"{fmt(p['tv_cpu_mix'], 3)} (CPU).", ""]
        moves = sorted({m for e in engines for m in u["engines"][e]["profile"]["moves"]})
        if moves:
            L += ["Search profile (pooled over runs): proposal share / CPU share / acceptance / "
                  "ms per proposal / worker-best improvements:", "",
                  "| move | " + " | ".join(engines) + " |", "|---|" + "---|" * len(engines)]
            for m in moves:
                cells = []
                for e in engines:
                    v = u["engines"][e]["profile"]["moves"].get(m)
                    cells.append("-" if v is None else
                                 f"{100 * v['prop_share']:.1f}% / {100 * v['cpu_share']:.1f}% / "
                                 f"{100 * v['accept']:.1f}% / {v['ms_per_prop']:.2f} / "
                                 f"{v['improved_worker']}")
                L.append(f"| {m} | " + " | ".join(cells) + " |")
            L.append("| restarts per CPU-h | " + " | ".join(
                fmt(u["engines"][e]["profile"]["restarts_per_cpu_h"]) + " " +
                json.dumps(u["engines"][e]["profile"]["restart_reason"]) for e in engines) + " |")
            L.append("")
        ign = sorted({s for e in engines for s in u["engines"][e]["sets_ignored"]})
        if ign:
            L += [f"(settings ignored by an engine that lacks the knob: {ign})", ""]
    return "\n".join(L)


def cmd_snapshot(args) -> int:
    """Freeze a copy of a package (sources and built native modules) as
    DEST/search/linear/<pkg>, with DEST/circuits and DEST/search/linear/seeds linked to the
    repository's, for ``--engine ...,root=DEST/search/linear`` (bench) or ``root=`` (traj)."""
    dest = Path(args.dest).resolve()
    lin = dest / "search" / "linear"
    if (lin / args.pkg).exists():
        raise SystemExit(f"{lin / args.pkg} exists")
    lin.mkdir(parents=True, exist_ok=True)
    shutil.copytree(LINEAR / args.pkg, lin / args.pkg,
                    ignore=shutil.ignore_patterns("__pycache__"))
    for link, target in ((dest / "circuits", REPO / "circuits"),
                         (lin / "seeds", LINEAR / "seeds")):
        if not link.exists():
            link.symlink_to(target)
    print(f"root={lin}  source {traj.source_digest(lin / args.pkg)}")
    return 0


def cmd_power(args) -> int:
    """Repetitions per engine for a two-sided rank-sum test (Noether's approximation, no ties:
    ties in final gate counts lower the power further), and the smallest exact p-value that
    R runs per engine can reach at all."""
    za = statistics.NormalDist().inv_cdf(1 - args.alpha / 2)
    zb = statistics.NormalDist().inv_cdf(args.power)
    print(f"two-sided alpha {args.alpha}, power {args.power}; A12 = P(engine A's final best is "
          "better than B's) + P(tie)/2")
    print(f"{'A12':>6} {'runs per engine':>16}")
    for a in args.a12:
        n_total = (za + zb) ** 2 / (12 * 0.25 * (a - 0.5) ** 2)
        print(f"{a:>6.2f} {math.ceil(n_total / 2):>16d}")
    print(f"\n{'R per engine':>12} {'smallest exact p (no ties)':>28}")
    for r in (2, 3, 4, 5, 6, 8, 10):
        print(f"{r:>12d} {2 / math.comb(2 * r, r):>28.4f}")
    return 0


def cmd_collect(args) -> int:
    sums = collect(Path(args.dir))
    print(f"{len(sums)} run summaries in {Path(args.dir) / 'summary'}")
    return 0


def cmd_report(args) -> int:
    out = Path(args.dir).resolve()
    spec = json.loads((out / "spec.json").read_text())
    sums = collect(out, spec)
    units = [analyse_unit(*u) for u in _units(spec["cases"], sums)]
    md = render_md(units, spec, out)
    (out / "report.md").write_text(md)
    (out / "report.json").write_text(json.dumps({"spec": spec, "units": units}, indent=1,
                                                default=repr))
    print(md)
    return 0


# ============================================================================================
def main(argv=None) -> int:
    p = argparse.ArgumentParser(prog="bench.py", description=__doc__.split("\n\n")[0])
    sub = p.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run", help="run a benchmark spec")
    r.add_argument("spec")
    r.add_argument("--out", required=True)
    r.add_argument("--engine", action="append", help="replace the spec's engines: "
                   "label=NAME,pkg=PKG[,set=K=V][,env=K=V][,root=DIR] (repeatable)")
    r.add_argument("--cpus", help="CPU list (default: the spec's [bench] cpus, else 12-17)")
    r.add_argument("--parallel", type=int, help="runs at a time (default: one per CPU)")
    r.add_argument("--only", action="append", help="substring filter on case names")
    r.set_defaults(func=cmd_run)
    c = sub.add_parser("collect", help="parse run directories into summaries")
    c.add_argument("dir")
    c.set_defaults(func=cmd_collect)
    q = sub.add_parser("report", help="write DIR/report.md and DIR/report.json")
    q.add_argument("dir")
    q.set_defaults(func=cmd_report)
    z = sub.add_parser("snapshot", help="freeze a copy of a package for later runs (root=)")
    z.add_argument("pkg")
    z.add_argument("dest")
    z.set_defaults(func=cmd_snapshot)
    w = sub.add_parser("power", help="repetitions needed for a given effect size (A12)")
    w.add_argument("--a12", type=float, nargs="+", default=[0.6, 0.7, 0.8, 0.9])
    w.add_argument("--alpha", type=float, default=0.05)
    w.add_argument("--power", type=float, default=0.8)
    w.set_defaults(func=cmd_power)
    args = p.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
