#!/usr/bin/env python3
"""Certify XOR circuits with Lean: python3 certify.py (circuits | RUN_DIR) [options]

  certify.py circuits            every linear-map circuit in circuits/ (folders with exactly one
                                 *.mat.txt; the AND/XOR S-box folders have none and are skipped)
  certify.py circuits/joltik     one map folder (or one *.circ.txt file)
  certify.py RUN_DIR             every record of an XORFlux v9 run directory
                                 (workers/*/records/*.json, matrix from targets/<key>.json)

For each circuit: gen_cert.py writes certs/<...>/<name>.lean, `lake env lean` checks it (in
search/linear/lean/XorCert), and the result is recorded: n, G, D, proof method, seconds, peak
memory, ok, the axioms Lean prints for the theorems, and (for circuits/) the verdict of
circuits/check.py on the same file, so that a disagreement is reported.

Options: --jobs N (default 2), --filter REGEX (on the path), --limit N, --timeout S (default
1800), --native-fallback (re-prove a circuit whose kernel proof failed by time-out or memory
with native_decide, labelled as such), --out DIR (default results/), --max-mem-gb G (ulimit -v
per Lean process; default none: under such a limit Lean 4.36 sometimes aborts with SIGABRT).
Writes <out>/<label>.json and <out>/<label>.md.  Standard library only.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE / "XorCert"
REPO = HERE.parents[2]
sys.path.insert(0, str(HERE))
import gen_cert  # noqa: E402

LAKE = os.path.expanduser("~/.elan/bin/lake")


def circuit_jobs(target):
    target = Path(target).resolve()
    files = [target] if target.is_file() else sorted(
        f for f in target.rglob("*.circ.txt") if "logs" not in f.relative_to(target).parts[:-1])
    jobs = []
    for f in files:
        mats = sorted(f.parent.glob("*.mat.txt"))
        if len(mats) != 1:
            continue                                    # Boolean (S-box) folder: not a linear map
        rel = f.relative_to(REPO) if f.is_relative_to(REPO) else Path(f.name)
        jobs.append(dict(kind="circuit", circuit=str(f), matrix=str(mats[0]), map=f.parent.name,
                         label=str(rel), cert=str(PKG / "certs" / "circuits" / f.parent.name /
                                                  (gen_cert.ident(f.name[:-len(".circ.txt")]) + ".lean"))))
    return jobs


def run_jobs(run_dir):
    run_dir = Path(run_dir).resolve()
    plan = json.loads((run_dir / "plan.json").read_text())
    jobs = []
    for rec in sorted(run_dir.glob("workers/*/records/*.json")):
        if rec.name.endswith(".verification.json"):
            continue
        meta = json.loads(rec.read_text()).get("metadata", {})
        key = meta.get("target")
        if key not in plan["targets"]:
            continue
        snap = run_dir / plan["targets"][key]["snapshot"]
        worker = rec.parent.parent.name
        jobs.append(dict(kind="record", circuit=str(rec), matrix=str(snap), map=key,
                         label=str(rec.relative_to(run_dir)),
                         cert=str(PKG / "certs" / "runs" / run_dir.name / worker /
                                  (gen_cert.ident(rec.stem) + ".lean"))))
    return jobs


def check_py(job):
    """circuits/check.py's verdict on the same circuit (None for records)."""
    if job["kind"] != "circuit":
        return None
    sys.path.insert(0, str(REPO / "circuits"))
    try:
        import check  # circuits/check.py
        res = check.check_linear(Path(job["circuit"]), Path(job["matrix"]))
        return "ok" if isinstance(res, tuple) else "FAIL: " + str(res)
    except Exception as e:                              # noqa: BLE001
        return "error: %s" % e


def lean_check(cert, timeout, max_mem_gb):
    limit = "ulimit -v %d; " % (max_mem_gb * 1024 * 1024) if max_mem_gb else ""
    cmd = ("%sexec /usr/bin/time -f '@@TIME %%e %%M' %s env lean %s" % (limit, LAKE, cert))
    t0 = time.time()
    try:
        p = subprocess.run(["bash", "-c", cmd], cwd=PKG, capture_output=True, text=True,
                           timeout=timeout)
        out, rc = p.stdout + p.stderr, p.returncode
    except subprocess.TimeoutExpired as e:
        out = ((e.stdout or b"").decode() if isinstance(e.stdout, bytes) else (e.stdout or "")) + "\nTIMEOUT"
        rc = -1
    wall = time.time() - t0
    m = re.search(r"@@TIME ([\d.]+) (\d+)", out)
    secs, mem = (float(m[1]), int(m[2]) // 1024) if m else (wall, None)
    axioms = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    errors = [l for l in out.splitlines() if "error" in l.lower()]
    return dict(rc=rc, secs=round(secs, 2), mem_mb=mem, axioms={k: v for k, v in axioms},
                errors=errors[:5], timeout="TIMEOUT" in out, tail=out.strip().splitlines()[-3:])


def do_job(job, args):
    res = dict(label=job["label"], map=job["map"], kind=job["kind"])
    try:
        d, text = gen_cert.build(job["circuit"], job["matrix"])
    except Exception as e:                              # noqa: BLE001
        res.update(ok=False, stage="generate", error=str(e), check_py=check_py(job))
        return res
    res.update(n=d["n"], G=d["G"], D=d["D"], outputs=len(d["outputs"]),
               source_link=d["sources"] is not None, cert=os.path.relpath(job["cert"], HERE))
    Path(job["cert"]).parent.mkdir(parents=True, exist_ok=True)
    Path(job["cert"]).write_text(text)
    r = lean_check(job["cert"], args.timeout, args.max_mem_gb)
    method = "decide +kernel"
    if r["rc"] != 0 and args.native_fallback and (r["timeout"] or r["mem_mb"] is None
                                                   or not r["errors"]):
        _, text = gen_cert.build(job["circuit"], job["matrix"], native=True)
        Path(job["cert"]).write_text(text)
        r = lean_check(job["cert"], args.timeout, args.max_mem_gb)
        method = "native_decide (WEAKER)"
    ax_ok = bool(r["axioms"]) and all(
        set(a.replace(" ", "").split(",")) <= {"propext", "Classical.choice", "Quot.sound", ""}
        for a in r["axioms"].values())
    res.update(method=method, ok=(r["rc"] == 0 and ax_ok), secs=r["secs"], mem_mb=r["mem_mb"],
               axioms=r["axioms"], errors=r["errors"], timeout=r["timeout"], lean_rc=r["rc"],
               check_py=check_py(job))
    if not res["ok"]:
        res["output_tail"] = r["tail"]
    return res


def markdown(results, title, total_secs):
    ok = [r for r in results if r.get("ok")]
    lines = ["# %s" % title, "",
             "%d/%d certified; total Lean time %.0f s (wall %.0f s)." % (
                 len(ok), len(results), sum(r.get("secs") or 0 for r in results), total_secs), ""]
    disagree = [r for r in results if r.get("check_py") and (r.get("check_py") == "ok") != bool(r.get("ok"))]
    if disagree:
        lines += ["**Disagreements with circuits/check.py:**", ""]
        lines += ["- %s: Lean %s, check.py %s" % (r["label"], "ok" if r.get("ok") else "FAIL",
                                                   r["check_py"]) for r in disagree] + [""]
    lines += ["| circuit | n | G | D | method | source link | s | MB | ok | check.py |",
              "|---|---|---|---|---|---|---|---|---|---|"]
    for r in results:
        lines.append("| %s | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
            r["label"], r.get("n", ""), r.get("G", ""), r.get("D", ""), r.get("method", r.get("stage", "")),
            "yes" if r.get("source_link") else "no", r.get("secs", ""), r.get("mem_mb", ""),
            "ok" if r.get("ok") else "**FAIL**", r.get("check_py") or ""))
    return "\n".join(lines) + "\n"


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("target", help="'circuits', a circuits/ folder or file, or a run directory")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--filter")
    ap.add_argument("--limit", type=int)
    ap.add_argument("--timeout", type=int, default=1800)
    ap.add_argument("--max-mem-gb", type=int, default=0,
                    help="ulimit -v per Lean process (default none: Lean reserves much virtual "
                         "memory and aborts under a tight limit)")
    ap.add_argument("--native-fallback", action="store_true")
    ap.add_argument("--out", default=str(HERE / "results"))
    ap.add_argument("--label")
    a = ap.parse_args(argv)
    target = REPO / "circuits" if a.target == "circuits" else Path(a.target)
    if (target / "plan.json").is_file():
        jobs, title = run_jobs(target), "Lean certificates: run %s" % target.name
    else:
        jobs, title = circuit_jobs(target), "Lean certificates: %s" % a.target
    if a.filter:
        jobs = [j for j in jobs if re.search(a.filter, j["label"])]
    if a.limit:
        jobs = jobs[:a.limit]
    subprocess.run([LAKE, "build"], cwd=PKG, check=True, capture_output=True)
    t0 = time.time()
    results = []
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(do_job, j, a): j for j in jobs}
        for f in cf.as_completed(futs):
            r = f.result()
            results.append(r)
            print("%-4s %-70s G=%s D=%s %ss %sMB %s" % ("ok" if r.get("ok") else "FAIL", r["label"],
                  r.get("G"), r.get("D"), r.get("secs"), r.get("mem_mb"), r.get("method", r.get("error", ""))),
                  flush=True)
    results.sort(key=lambda r: r["label"])
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    label = a.label or (target.name if a.target != "circuits" else "circuits")
    (out / (label + ".json")).write_text(json.dumps(dict(title=title, wall_secs=round(time.time() - t0, 1),
                                                        results=results), indent=1) + "\n")
    (out / (label + ".md")).write_text(markdown(results, title, time.time() - t0))
    bad = [r for r in results if not r.get("ok")]
    print("%d/%d ok; summary in %s" % (len(results) - len(bad), len(results), out / (label + ".md")))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
