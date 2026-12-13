#!/usr/bin/env python3
"""Behaviour summary of XORFlux run directories (v8 ``xorflux`` and v9 ``xorflux9``).

    python3 search/linear/bench9/analyze.py RUN [RUN ...] [--out DIR] [--buckets N]
                                            [--lineage-max N] [--quiet]

``RUN`` is a run directory (``quick`` or campaign: it has ``workers/<id>/events*.jsonl``), or
a directory holding run directories (e.g. ``/tmp/bench9/early/runs/mc-cap4-july91``: every run
below it is analysed).  Prints a markdown report and writes ``analysis.md`` and
``analysis.json`` into ``--out`` (default ``RUN/analysis`` for one writable run, else
``./analysis``).

What it answers, per run (all from the telemetry of ``xorflux9/telemetry/schema.md``; read-only):

* timeline: every new worker best and every new group frontier point (time, iteration, move);
* improvements: each worker-best / frontier improvement with move, components, phase, plateau
  age in proposals, chain age, root and its source, restart reason that opened the chain, and
  the lineage chain back to the seed or root (``parent`` links, crossing workers through
  shared roots), so "exactly how was each improvement found" is one command;
* moves: proposals, CPU share, valid / accepted / neutral / uphill rates, chain and worker
  improvements and yield per CPU-second, overall and per time bucket (from ``epoch`` events);
* restarts by reason and source with outcome (did the new chain improve on its start, did it
  produce a new worker best), restart failures;
* plateaus: lengths in proposals (quantiles, histogram), exits by kind, how many ended in an
  improvement;
* repair phase: entries, lengths, exits, expiries, repair loops;
* sharing: pulls, adopts, pool growth, fleet diversity (campaign runs);
* throughput: proposals per CPU-second per worker over time;
* anomaly flags: long stretches with zero accepted proposals, verify failures, repair-revert
  loops, failed restarts, dead moves, crash-cut lines, workers without a ``stop``.

Standard library only.  Never writes into a run directory unless it is the ``--out`` target.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

SEGMENT = re.compile(r"^(?P<stem>.+)-(?P<n>\d{6})\.jsonl$")
COUNTERS = ("proposals", "valid", "accepted", "neutral", "uphill", "improved_chain",
            "improved_worker", "work", "cpu_s")


# ----------------------------------------------------------------------------- reading
def log_segments(path: Path) -> list[Path]:
    """Rotated segments ascending, then the current file (schema.md section 1)."""
    stem = path.stem
    rotated = []
    if path.parent.is_dir():
        for p in path.parent.iterdir():
            m = SEGMENT.match(p.name)
            if m and m["stem"] == stem:
                rotated.append((int(m["n"]), p))
    out = [p for _, p in sorted(rotated)]
    if path.exists():
        out.append(path)
    return out


def read_log(path: Path, errors: list) -> list[dict]:
    out = []
    for seg in log_segments(path):
        with open(seg, "rb") as fh:
            for n, raw in enumerate(fh, 1):
                raw = raw.strip()
                if not raw:
                    continue
                try:
                    rec = json.loads(raw)
                except ValueError:
                    errors.append(f"{seg}:{n}")
                    continue
                if isinstance(rec, dict):
                    out.append(rec)
    return out


def find_runs(paths) -> list[Path]:
    runs = []
    for p in paths:
        p = Path(p).resolve()
        if (p / "workers").is_dir():
            runs.append(p)
            continue
        found = sorted({w.parent.parent for w in p.glob("**/workers/*/events.jsonl")})
        found += sorted({w.parent.parent for w in p.glob("**/workers/*/events-000001.jsonl")}
                        - set(found))
        if not found:
            print(f"analyze: no run directory under {p}", file=sys.stderr)
        runs.extend(found)
    seen, out = set(), []
    for r in runs:
        if r not in seen:
            seen.add(r)
            out.append(r)
    return out


def load_json(path: Path):
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


# ----------------------------------------------------------------------------- helpers
def sc(s) -> str:
    """``{gates, depth}`` -> ``g@d``."""
    if isinstance(s, dict):
        return f"{s.get('gates')}@{s.get('depth')}"
    if isinstance(s, (list, tuple)) and len(s) == 2:
        return f"{s[0]}@{s[1]}"
    return "-" if s is None else str(s)


def key(s):
    if isinstance(s, dict):
        return (s.get("gates") if s.get("gates") is not None else 10**9,
                s.get("depth") if s.get("depth") is not None else 10**9)
    if isinstance(s, (list, tuple)) and len(s) == 2:
        return tuple(s)
    return (10**9, 10**9)


def pct(a, b, digits=1) -> str:
    return "-" if not b else f"{100.0 * a / b:.{digits}f}%"


def num(x, digits=0) -> str:
    if x is None:
        return "-"
    if isinstance(x, float) and (math.isnan(x) or math.isinf(x)):
        return str(x)
    if digits == 0:
        x = round(x)
        if abs(x) >= 10_000_000:
            return f"{x / 1e6:.1f}M"
        if abs(x) >= 100_000:
            return f"{x / 1e3:.0f}k"
        return str(x)
    return f"{x:.{digits}f}"


def quantiles(xs, qs=(0.5, 0.9, 0.99)):
    if not xs:
        return [None] * len(qs)
    s = sorted(xs)
    return [s[min(len(s) - 1, int(q * len(s)))] for q in qs]


def table(headers, rows) -> list[str]:
    out = ["| " + " | ".join(headers) + " |", "|" + "|".join("---" for _ in headers) + "|"]
    for r in rows:
        out.append("| " + " | ".join("" if c is None else str(c) for c in r) + " |")
    return out


def add(dst: dict, src: dict) -> None:
    for k in COUNTERS:
        v = src.get(k)
        if isinstance(v, (int, float)):
            dst[k] = dst.get(k, 0) + v


# ----------------------------------------------------------------------------- per run
class Run:
    def __init__(self, path: Path, buckets: int):
        self.path = path
        self.errors: list[str] = []
        self.plan = load_json(path / "plan.json") or {}
        self.engine = self._engine_label()
        self.workers: dict[str, list[dict]] = {}
        for wdir in sorted((path / "workers").iterdir()):
            if not wdir.is_dir():
                continue
            evs = read_log(wdir / "events.jsonl", self.errors)
            if evs:
                self.workers[wdir.name] = evs
        self.coord = read_log(path / "campaign.jsonl", self.errors) \
            if (path / "campaign.jsonl").exists() or (path / "campaign-000001.jsonl").exists() \
            else []
        self.buckets = buckets
        self.group_of = {}
        for w, evs in self.workers.items():
            for e in evs:
                if e.get("ev") in ("start", "resume"):
                    self.group_of[w] = e.get("group") or "-"
                    break

    def _engine_label(self) -> str:
        backend = self.plan.get("backend") or "?"
        parts = self.path.parts
        tag = parts[-2] if len(parts) >= 2 else ""
        return f"{backend}" + (f" ({tag})" if tag and tag not in ("runs",) else "")

    @property
    def label(self) -> str:
        return "/".join(self.path.parts[-3:])

    def of(self, ev: str):
        for w, evs in self.workers.items():
            for e in evs:
                if e.get("ev") == ev:
                    yield w, e

    # ------------------------------------------------------------------ analysis
    def analyse(self, lineage_max: int) -> dict:
        res = {"run": str(self.path), "label": self.label, "engine": self.engine,
               "plan": {k: self.plan.get(k) for k in ("name", "backend", "duration", "seed",
                                                       "sharing", "cli_set")},
               "groups": [{k: g.get(k) for k in ("name", "target", "count", "depth_cap",
                                                 "objective", "seeds")}
                          for g in self.plan.get("groups", [])],
               "workers": {}, "anomalies": [], "json_errors": self.errors[:20],
               "json_error_count": len(self.errors)}
        res["overview"] = self._overview()
        res["improvements"] = self._improvements(lineage_max)
        res["timeline"] = self._timeline(res["improvements"])
        res["moves"], res["move_buckets"] = self._moves()
        res["throughput"] = self._throughput()
        res["restarts"] = self._restarts()
        res["plateaus"] = self._plateaus()
        res["repair"] = self._repair()
        res["sharing"] = self._sharing()
        res["anomalies"] = self._anomalies(res)
        return res

    def _overview(self) -> dict:
        out = {}
        for w, evs in self.workers.items():
            start = next((e for e in evs if e.get("ev") in ("start", "resume")), {})
            stop = next((e for e in reversed(evs) if e.get("ev") == "stop"), None)
            backend = next((e.get("backend") for e in evs if e.get("ev") == "backend"), None)
            epochs = [e for e in evs if e.get("ev") == "epoch"]
            tot = {}
            if stop and isinstance(stop.get("totals"), dict):
                for c in stop["totals"].values():
                    add(tot, c)
            else:
                for e in epochs:
                    for c in (e.get("moves") or {}).values():
                        add(tot, c)
            last_t = max((e.get("t") or 0 for e in evs), default=0)
            first_t = start.get("t") or 0
            imps = [e for e in evs if e.get("ev") == "improve" and e.get("kind") != "frontier"]
            out[w] = {
                "group": start.get("group"), "target": start.get("target"),
                "depth_cap": start.get("depth_cap"), "seed": start.get("seed"),
                "backend": backend or ("python (v8)" if "xorflux9" not in self.engine
                                       else "python?"),
                "affinity": (start.get("env") or {}).get("affinity"),
                "best": ((stop or {}).get("best") or (imps[-1].get("after") if imps else None)
                         or next((e.get("worker_best") for e in reversed(epochs)
                                  if e.get("worker_best")), None)),
                "improvements": len(imps),
                "frontier_points": sum(1 for e in evs if e.get("ev") == "improve"
                                       and e.get("kind") == "frontier"),
                "restarts": sum(1 for e in evs if e.get("ev") == "restart"),
                "wall_s": (stop or {}).get("wall_s", last_t - first_t),
                "cpu_s": (stop or {}).get("cpu_s", sum(e.get("cpu_s") or 0 for e in epochs)),
                "proposals": tot.get("proposals", 0), "accepted": tot.get("accepted", 0),
                "neutral": tot.get("neutral", 0), "uphill": tot.get("uphill", 0),
                "valid": tot.get("valid", 0), "move_cpu_s": tot.get("cpu_s", 0.0),
                "stopped": stop.get("reason") if stop else None,
            }
            o = out[w]
            o["proposals_per_cpu_s"] = (o["proposals"] / o["cpu_s"]) if o["cpu_s"] else None
        return out

    # -- improvements and lineage
    def _improvements(self, lineage_max: int) -> list[dict]:
        restarts_by_chain = {}
        for w, e in self.of("restart"):
            restarts_by_chain[e.get("chain")] = e
        chain_start = {}
        for w, evs in self.workers.items():
            for e in evs:
                if e.get("ev") in ("start", "resume") and e.get("chain"):
                    chain_start.setdefault(e["chain"], {"source": e.get("source") or "seed",
                                                        "reason": e.get("ev")})
        imps = []
        for w, e in self.of("improve"):
            imps.append((e.get("t") or 0, w, e))
        imps.sort(key=lambda x: (x[0], x[1]))
        by_id = {e.get("id"): e for _, _, e in imps}
        rows = []
        for t, w, e in imps:
            chain = e.get("chain")
            rs = restarts_by_chain.get(chain)
            opened_by = (f"restart:{rs.get('reason')}/{rs.get('source')}" if rs
                         else f"{(chain_start.get(chain) or {}).get('reason', 'start')}")
            # lineage: follow parent links back
            lin, seen, cur = [], set(), e
            while cur is not None and len(lin) < 100000:
                pid = cur.get("parent")
                if not pid or pid in seen:
                    break
                seen.add(pid)
                nxt = by_id.get(pid)
                if nxt is None:
                    lin.append({"id": pid, "move": None})
                    break
                lin.append({"id": pid, "move": nxt.get("move"), "after": sc(nxt.get("after")),
                            "worker": nxt.get("worker")})
                cur = nxt
            origin = cur if cur is not None else e
            moves = Counter(x["move"] for x in lin if x.get("move"))
            row = {
                "id": e.get("id"), "worker": w, "t": round(t, 3), "it": e.get("it"),
                "kind": e.get("kind"), "before": sc(e.get("before")), "after": sc(e.get("after")),
                "move": e.get("move"), "components": e.get("components"),
                "phase": e.get("phase"), "plateau_age_it": e.get("plateau_age_it"),
                "plateau_distinct": e.get("plateau_distinct"),
                "chain_age_it": e.get("it_since_root"), "chain_age_s": e.get("s_since_root"),
                "it_since_prev": e.get("it_since_prev"),
                "chain": chain, "root": e.get("root"), "root_source": e.get("root_source"),
                "opened_by": opened_by, "donor": e.get("donor"),
                "verified": e.get("verified"), "replayable": e.get("replayable"),
                "symdiff": e.get("symdiff"),
                "lineage_len": len(lin),
                "lineage_origin": {"id": origin.get("id"), "move": origin.get("move"),
                                   "root": origin.get("root"),
                                   "root_source": origin.get("root_source"),
                                   "worker": origin.get("worker")},
                "lineage_moves": dict(moves.most_common()),
                "lineage": [x["id"] for x in lin[:lineage_max]],
                "lineage_cross_worker": any(x.get("worker") not in (None, w) for x in lin),
            }
            rows.append(row)
        return rows

    def _timeline(self, imps) -> dict:
        per_worker = defaultdict(list)
        group_front = defaultdict(list)          # group -> [(t, point, worker, id, move)]
        fronts = defaultdict(list)
        for r in imps:
            if r["kind"] != "frontier":
                per_worker[r["worker"]].append([r["t"], r["it"], r["after"], r["move"]])
        # Group frontier: coordinator frontier events when present, else derived.
        if any(e.get("ev") == "frontier" for e in self.coord):
            for e in self.coord:
                if e.get("ev") == "frontier":
                    grp = e.get("group") or "-"
                    group_front[grp].append([round(e.get("t") or 0, 3), sc(e.get("point")),
                                             e.get("by"), e.get("improvement"), e.get("move"),
                                             e.get("kind")])
        else:
            for r in imps:
                grp = self.group_of.get(r["worker"], "-")
                p = tuple(int(x) for x in r["after"].split("@")) if "@" in r["after"] \
                    and "None" not in r["after"] else None
                if p is None:
                    continue
                f = fronts[grp]
                if any(q[0] <= p[0] and q[1] <= p[1] for q in f):
                    continue
                fronts[grp] = [q for q in f if not (p[0] <= q[0] and p[1] <= q[1])] + [p]
                group_front[grp].append([r["t"], r["after"], r["worker"], r["id"], r["move"],
                                         r["kind"]])
        return {"worker_best": dict(per_worker), "group_frontier": dict(group_front)}

    # -- moves
    def _moves(self):
        epochs = [(w, e) for w, e in self.of("epoch")]
        tot = defaultdict(dict)
        if not epochs:
            # v8/v9 quick runs always have at least the partial epoch; fall back to stop totals
            for w, e in self.of("stop"):
                for m, c in (e.get("totals") or {}).items():
                    add(tot[m], c)
            return self._move_rows(tot), []
        tmax = max(e.get("t") or 0 for _, e in epochs) or 1.0
        nb = max(1, self.buckets)
        width = tmax / nb
        bt = [defaultdict(dict) for _ in range(nb)]
        for w, e in epochs:
            t = e.get("t") or 0
            # an epoch covers (t - dt, t]: bucket by its midpoint
            mid = t - (e.get("dt") or 0) / 2
            b = min(nb - 1, max(0, int(mid / width))) if width > 0 else 0
            for m, c in (e.get("moves") or {}).items():
                add(tot[m], c)
                add(bt[b][m], c)
        buckets = []
        for i, b in enumerate(bt):
            buckets.append({"from_s": round(i * width, 1), "to_s": round((i + 1) * width, 1),
                            "moves": self._move_rows(b)})
        return self._move_rows(tot), buckets

    @staticmethod
    def _move_rows(tot) -> list[dict]:
        cpu_all = sum(c.get("cpu_s", 0) for c in tot.values()) or 0.0
        prop_all = sum(c.get("proposals", 0) for c in tot.values()) or 0
        rows = []
        for m, c in sorted(tot.items(), key=lambda kv: -kv[1].get("cpu_s", 0)):
            p = c.get("proposals", 0)
            cpu = c.get("cpu_s", 0.0)
            rows.append({
                "move": m, "proposals": p, "prop_share": p / prop_all if prop_all else None,
                "cpu_s": round(cpu, 3), "cpu_share": cpu / cpu_all if cpu_all else None,
                "us_per_prop": 1e6 * cpu / p if p else None,
                "valid_rate": c.get("valid", 0) / p if p else None,
                "accept_rate": c.get("accepted", 0) / p if p else None,
                "neutral_rate": c.get("neutral", 0) / p if p else None,
                "uphill_rate": c.get("uphill", 0) / p if p else None,
                "improved_chain": c.get("improved_chain", 0),
                "improved_worker": c.get("improved_worker", 0),
                "chain_imp_per_cpu_h": 3600 * c.get("improved_chain", 0) / cpu if cpu else None,
            })
        return rows

    def _throughput(self) -> dict:
        out = {}
        for w, evs in self.workers.items():
            rows = []
            for e in evs:
                if e.get("ev") != "epoch":
                    continue
                cpu = e.get("cpu_s") or 0
                its = e.get("its") or 0
                acc = sum((c or {}).get("accepted", 0) for c in (e.get("moves") or {}).values())
                rows.append({"t": round(e.get("t") or 0, 1), "its": its, "cpu_s": round(cpu, 2),
                             "prop_per_cpu_s": round(its / cpu, 1) if cpu > 0.5 else None,
                             "accepted": acc, "partial": bool(e.get("partial")),
                             "phase": e.get("phase"), "chain_best": sc(e.get("chain_best")),
                             "worker_best": sc(e.get("worker_best") or e.get("best"))})
            out[w] = rows
        return out

    # -- restarts
    def _restarts(self) -> dict:
        rows = []
        for w, evs in self.workers.items():
            chains = []           # (restart event, improvements on that chain, chain best)
            imp_by_chain = Counter()
            for e in evs:
                if e.get("ev") == "improve" and e.get("kind") != "frontier":
                    imp_by_chain[e.get("chain")] += 1
            restarts = [e for e in evs if e.get("ev") == "restart"]
            last_epoch = next((e for e in reversed(evs) if e.get("ev") == "epoch"), {})
            cap = next((e.get("depth_cap") for e in evs if e.get("ev") in ("start", "resume")),
                       None)
            prev_revert = None
            for i, e in enumerate(restarts):
                nxt = restarts[i + 1] if i + 1 < len(restarts) else None
                end_best = ((nxt.get("prev") or {}).get("best") if nxt
                            else last_epoch.get("chain_best"))
                age_it = ((nxt.get("prev") or {}).get("age_it") if nxt
                          else (evs[-1].get("it") or 0) - (e.get("it") or 0))
                start = e.get("start")
                # a chain best deeper than the real cap (repair phase) is not an improvement
                feasible = (isinstance(end_best, dict) and (cap is None or end_best.get("depth")
                                                             is None or end_best["depth"] <= cap))
                improved = (feasible and key(end_best) < key(start)) if end_best and start \
                    else None
                same = e.get("source") == "best" and prev_revert == sc(start)
                if e.get("source") == "best":
                    prev_revert = sc(start)
                rows.append({"worker": w, "t": e.get("t"), "it": e.get("it"),
                             "reason": e.get("reason"), "source": e.get("source"),
                             "start": sc(start), "end_best": sc(end_best),
                             "chain_improved": bool(improved)
                             or imp_by_chain.get(e.get("chain"), 0) > 0,
                             "worker_bests": imp_by_chain.get(e.get("chain"), 0),
                             "age_it": age_it, "adopt": bool((e.get("root") or {}).get("adopt")),
                             "same_as_prev_best": same})
        table_ = defaultdict(lambda: {"n": 0, "chain_improved": 0, "worker_best": 0,
                                      "age_it": [], "same": 0})
        for r in rows:
            k = (r["reason"], r["source"])
            t = table_[k]
            t["n"] += 1
            t["chain_improved"] += bool(r["chain_improved"])
            t["worker_best"] += r["worker_bests"] > 0
            t["same"] += bool(r["same_as_prev_best"])
            if isinstance(r["age_it"], int):
                t["age_it"].append(r["age_it"])
        summary = []
        for (reason, source), t in sorted(table_.items(), key=lambda kv: -kv[1]["n"]):
            q = quantiles(t["age_it"], (0.5,))
            summary.append({"reason": reason, "source": source, "n": t["n"],
                            "chain_improved": t["chain_improved"],
                            "reached_worker_best": t["worker_best"],
                            "revert_same_best": t["same"], "median_chain_it": q[0]})
        failed = [{"worker": w, "t": e.get("t"), "reason": e.get("reason"),
                   "tried": e.get("tried")} for w, e in self.of("restart_failed")]
        return {"summary": summary, "events": rows, "failed": failed}

    # -- plateaus
    def _plateaus(self) -> dict:
        pls = [e for _, e in self.of("plateau")]
        lens = [e.get("age_it") or e.get("proposals") or 0 for e in pls]
        exits = Counter(e.get("exit") for e in pls)
        improved = [e for e in pls if e.get("exit") == "improve"]
        to_worker = [e for e in improved if e.get("improvement")]
        hist_edges = [1_000, 10_000, 100_000, 1_000_000, 10_000_000]
        hist = Counter()
        hist_imp = Counter()
        for e, n in zip(pls, lens):
            b = next((f"<{num(x)}" for x in hist_edges if n < x), f">={num(hist_edges[-1])}")
            hist[b] += 1
            if e.get("exit") == "improve":
                hist_imp[b] += 1
        q = quantiles(lens, (0.5, 0.9, 0.99))
        qi = quantiles([e.get("age_it") or 0 for e in improved], (0.5, 0.9, 1.0 - 1e-9))
        distinct = [e.get("distinct_states") or 0 for e in pls]
        return {"n": len(pls), "exits": dict(exits), "len_p50": q[0], "len_p90": q[1],
                "len_p99": q[2], "len_max": max(lens, default=None),
                "improve_len_p50": qi[0], "improve_len_p90": qi[1], "improve_len_max": qi[2],
                "ended_in_worker_best": len(to_worker),
                "histogram": {b: [hist[b], hist_imp[b]] for b in
                              [f"<{num(x)}" for x in hist_edges] + [f">={num(hist_edges[-1])}"]},
                "distinct_p50": quantiles(distinct, (0.5,))[0],
                "distinct_max": max(distinct, default=None),
                "open_at_end": {w: (next((e for e in reversed(evs) if e.get("ev") == "epoch"),
                                         {}).get("plateau") or {}).get("age_it")
                                for w, evs in self.workers.items()}}

    # -- repair phase
    def _repair(self) -> dict:
        entries, lengths, exits = 0, [], Counter()
        imps_in_repair = 0
        for w, evs in self.workers.items():
            open_it = None
            for e in evs:
                ev = e.get("ev")
                if ev == "phase":
                    if e.get("to") == "repair" and open_it is None:
                        entries += 1
                        open_it = e.get("it") or 0
                    elif e.get("from") == "repair" and open_it is not None:
                        lengths.append((e.get("it") or 0) - open_it)
                        exits[f"{e.get('to')}:{e.get('reason')}"] += 1
                        open_it = None
                elif ev == "improve" and e.get("phase") == "repair":
                    imps_in_repair += 1
        restarts = Counter(e.get("reason") for _, e in self.of("restart")
                           if str(e.get("reason", "")).startswith("repair"))
        loops = [e for _, e in self.of("repair_loop")]
        q = quantiles(lengths, (0.5, 0.9))
        return {"entries": entries, "closed": len(lengths), "len_p50": q[0], "len_p90": q[1],
                "len_max": max(lengths, default=None), "exits": dict(exits),
                "improvements_in_repair": imps_in_repair, "restarts": dict(restarts),
                "repair_loop_events": len(loops),
                "repair_loop_max_streak": max((e.get("streak") or 0 for e in loops),
                                              default=0)}

    # -- sharing
    def _sharing(self) -> dict:
        pulls = [e for _, e in self.of("pull")]
        adopt_pulls = sum(1 for e in pulls if e.get("adopt"))
        adopt_restarts = sum(1 for _, e in self.of("restart") if e.get("reason") == "adopt")
        adopt_best = sum(1 for _ in self.of("adopt_best"))
        shared_imps = sum(1 for _, e in self.of("improve") if e.get("root_source") == "shared")
        pool = [e for e in self.coord if e.get("ev") == "pool"]
        pool_series = [[round(e.get("t") or 0, 1), sc(e.get("point")), e.get("size"),
                        e.get("distinct")] for e in pool]
        fd = [e for e in self.coord if e.get("ev") == "fleet_diversity"]
        fd_series = [[round(e.get("t") or 0, 1), e.get("scope"), e.get("n"), e.get("distinct"),
                      None if e.get("mean") is None else round(e["mean"], 3),
                      None if e.get("min") is None else round(e["min"], 3),
                      bool(e.get("alarm"))] for e in fd]
        gw = [e for e in self.coord if e.get("ev") == "group_watch"]
        gw_last = {}
        for e in gw:
            gw_last[e.get("group")] = {"t": e.get("t"), "chains": e.get("chains"),
                                       "bests": e.get("bests"),
                                       "workers": e.get("workers")}
        alarms = [e for e in self.coord if e.get("ev") in ("collapse_alarm", "collapse_cleared")]
        return {"pulls": len(pulls), "pull_empty": None, "adopt_pulls": adopt_pulls,
                "adopt_restarts": adopt_restarts, "adopt_best": adopt_best,
                "improvements_on_shared_chains": shared_imps,
                "pool_events": len(pool), "pool_series": pool_series[-50:],
                "fleet_diversity": fd_series, "group_watch_events": len(gw),
                "group_watch_last": gw_last, "collapse_events": len(alarms)}

    # -- anomalies
    def _anomalies(self, res) -> list[str]:
        out = []
        if self.errors:
            out.append(f"{len(self.errors)} undecodable JSONL line(s) (crash-cut?), "
                       f"first {self.errors[0]}")
        for w, o in res["overview"].items():
            if o["stopped"] is None:
                out.append(f"{w}: no stop event (crashed or still running)")
            elif any(x in str(o["stopped"]).lower() for x in ("error", "exception", "crash",
                                                               "fail", "killed")):
                out.append(f"{w}: stopped with reason {o['stopped']!r}")
        for w, rows in res["throughput"].items():
            run = best = 0
            t0 = None
            for r in rows:
                if r["its"] and r["accepted"] == 0:
                    run += 1
                    t0 = r["t"] if run == 1 else t0
                    best = max(best, run)
                else:
                    run = 0
            if best >= 3:
                out.append(f"{w}: {best} consecutive epochs with proposals and zero accepted")
            rates = [r["prop_per_cpu_s"] for r in rows if r["prop_per_cpu_s"] and not r["partial"]]
            if len(rates) >= 4:
                head = sum(rates[:2]) / 2
                tail = sum(rates[-2:]) / 2
                if head and tail < 0.5 * head:
                    out.append(f"{w}: throughput fell from {head:.0f} to {tail:.0f} proposals/CPU-s")
        for w, e in self.of("verify_fail"):
            out.append(f"{w}: verify_fail at t={e.get('t')} kind={e.get('kind')} id={e.get('id')}")
        bad = [r for r in res["improvements"] if r["verified"] is False]
        if bad:
            out.append(f"{len(bad)} improvement(s) with verified=false")
        for w, e in self.of("warn"):
            out.append(f"{w}: warn {e.get('kind')}: {e.get('message') or e.get('move')}")
        if res["restarts"]["failed"]:
            out.append(f"{len(res['restarts']['failed'])} restart_failed event(s)")
        # repair-revert loops: consecutive repair_expired reverts to the same best
        for w in self.workers:
            streak = top = 0
            for r in res["restarts"]["events"]:
                if r["worker"] != w:
                    continue
                if r["reason"] in ("repair_expired", "repair_loop") and r["same_as_prev_best"]:
                    streak += 1
                    top = max(top, streak)
                else:
                    streak = 0
            if top >= 5:
                out.append(f"{w}: repair-revert loop, {top} consecutive repair_expired reverts "
                           f"to the same worker best")
        n_rs = sum(s["n"] for s in res["restarts"]["summary"])
        n_imp = sum(s["chain_improved"] for s in res["restarts"]["summary"])
        if n_rs >= 10 and n_imp == 0:
            out.append(f"none of {n_rs} restarted chains improved on its start")
        for r in res["improvements"]:
            if r["replayable"] is None and r["move"] and not str(r["move"]).startswith("root"):
                out.append(f"{r['id']}: improve event without replay info")
                break
        return out


# ----------------------------------------------------------------------------- rendering
def render(res: dict, top: int, lineage_show: int) -> list[str]:
    L = [f"## {res['label']}  [{res['engine']}]", ""]
    g = res["groups"]
    if g:
        L.append("groups: " + "; ".join(
            f"{x['name']} = {x['target']} cap {x['depth_cap']} x{x['count']}"
            f" seeds {[Path(s).name for s in (x['seeds'] or [])]}" for x in g))
    L.append(f"duration {res['plan'].get('duration')} s, seed {res['plan'].get('seed')}, "
             f"settings: {' '.join(res['plan'].get('cli_set') or []) or 'defaults'}")
    L.append("")
    L.append("### Workers")
    rows = []
    for w, o in res["overview"].items():
        rows.append([w, o["group"], o["backend"], sc(o["best"]), o["improvements"],
                     o["frontier_points"], o["restarts"], num(o["proposals"]),
                     num(o["cpu_s"], 1), num(o["proposals_per_cpu_s"]),
                     pct(o["accepted"], o["proposals"]), pct(o["neutral"], o["proposals"]),
                     pct(o["uphill"], o["proposals"], 2), o["stopped"]])
    L += table(["worker", "group", "backend", "best", "imps", "frontier", "restarts",
                "proposals", "cpu s", "prop/cpu-s", "accept", "neutral", "uphill", "stop"], rows)
    L.append("")

    L.append("### Timeline (group frontier)")
    for grp, pts in res["timeline"]["group_frontier"].items():
        L.append(f"- {grp}: " + ", ".join(f"{p[1]} @{num(p[0], 1)}s ({p[2]}, {p[4]})"
                                          for p in pts[-top:]))
    L.append("")
    L.append("### Worker-best timeline")
    for w, pts in res["timeline"]["worker_best"].items():
        shown = pts if len(pts) <= 12 else pts[:3] + [None] + pts[-8:]
        L.append(f"- {w}: " + ", ".join("..." if p is None else f"{p[2]} @{num(p[0], 1)}s"
                                        for p in shown))
    L.append("")

    imps = res["improvements"]
    L.append(f"### Improvements ({len(imps)}; last {min(top, len(imps))} shown, all in JSON)")
    rows = []
    for r in imps[-top:]:
        lin = r["lineage_origin"]
        rows.append([r["id"], num(r["t"], 1), r["kind"], f"{r['before']}->{r['after']}",
                     r["move"], "+".join(r["components"] or []), r["phase"],
                     num(r["plateau_age_it"]), num(r["chain_age_it"]),
                     f"{r['root_source']} {r['root']}", r["opened_by"],
                     f"{r['lineage_len']} <- {lin['id']} ({lin['root_source']})",
                     r["replayable"], r["verified"]])
    L += table(["id", "t s", "kind", "score", "move", "components", "phase", "plateau prop",
                "chain age prop", "root", "chain opened by", "lineage len <- origin",
                "replay", "verified"], rows)
    if imps:
        last = imps[-1]
        L.append("")
        L.append(f"Lineage of the last improvement {last['id']} ({last['after']}): "
                 + " <- ".join(last["lineage"][:lineage_show])
                 + (" ..." if last["lineage_len"] > lineage_show else "")
                 + f"; origin {last['lineage_origin']}; moves on the lineage: "
                 + ", ".join(f"{m} {n}" for m, n in last["lineage_moves"].items()))
    by_move = Counter((r["move"], r["phase"]) for r in imps if r["kind"] != "frontier")
    L.append("")
    L.append("Worker bests by (move, phase): " + ", ".join(
        f"{m}/{p} {n}" for (m, p), n in by_move.most_common()))
    pa = [r["plateau_age_it"] for r in imps if isinstance(r["plateau_age_it"], int)]
    q = quantiles(pa, (0.5, 0.9))
    L.append(f"Plateau age at improvement (proposals): p50 {num(q[0])}, p90 {num(q[1])}, "
             f"max {num(max(pa, default=None))}")
    L.append("")

    L.append("### Moves (all epochs)")
    L += move_table(res["moves"])
    L.append("")
    if len(res["move_buckets"]) > 1:
        L.append("### Moves per time bucket (CPU share / accept rate / chain imps)")
        moves = [m["move"] for m in res["moves"]]
        hdr = ["move"] + [f"{b['from_s']:.0f}-{b['to_s']:.0f}s" for b in res["move_buckets"]]
        rows = []
        for m in moves:
            row = [m]
            for b in res["move_buckets"]:
                x = next((r for r in b["moves"] if r["move"] == m), None)
                row.append("-" if x is None else
                           f"{pct(x['cpu_share'] or 0, 1, 0)} / {pct(x['accept_rate'] or 0, 1)}"
                           f" / {x['improved_chain']}")
            rows.append(row)
        L += table(hdr, rows)
        L.append("")

    L.append("### Throughput (proposals per CPU-second per epoch)")
    for w, rows_ in res["throughput"].items():
        xs = [r for r in rows_ if r["prop_per_cpu_s"]]
        if not xs:
            continue
        shown = xs if len(xs) <= 12 else xs[:4] + [None] + xs[-6:]
        L.append(f"- {w}: " + " ".join("..." if r is None else f"{num(r['prop_per_cpu_s'])}"
                                       for r in shown))
    L.append("")

    rs = res["restarts"]
    L.append(f"### Restarts ({sum(s['n'] for s in rs['summary'])}, failed {len(rs['failed'])})")
    if rs["summary"]:
        L += table(["reason", "source", "n", "chain improved", "reached worker best",
                    "revert to the same best as the previous revert", "median chain prop"],
                   [[s["reason"], s["source"], s["n"], s["chain_improved"],
                     s["reached_worker_best"], s["revert_same_best"], num(s["median_chain_it"])]
                    for s in rs["summary"]])
    L.append("")

    p = res["plateaus"]
    L.append(f"### Plateaus ({p['n']} logged)")
    L.append(f"exits {p['exits']}; length (proposals) p50 {num(p['len_p50'])} p90 "
             f"{num(p['len_p90'])} p99 {num(p['len_p99'])} max {num(p['len_max'])}; ended in "
             f"improvement: p50 {num(p['improve_len_p50'])} p90 {num(p['improve_len_p90'])} "
             f"max {num(p['improve_len_max'])}; closed by a worker best "
             f"{p['ended_in_worker_best']}; distinct states p50 {p['distinct_p50']} max "
             f"{p['distinct_max']}")
    L.append("histogram [all, ended in improve]: " + ", ".join(
        f"{b}: {v}" for b, v in p["histogram"].items() if v[0]))
    L.append("open plateau at end (proposals): " + ", ".join(
        f"{w} {num(v)}" for w, v in p["open_at_end"].items()))
    L.append("")

    r = res["repair"]
    L.append("### Repair phase")
    L.append(f"entries {r['entries']} (closed {r['closed']}), length p50 {num(r['len_p50'])} "
             f"p90 {num(r['len_p90'])} max {num(r['len_max'])} proposals; exits {r['exits']}; "
             f"improvements found in repair {r['improvements_in_repair']}; repair restarts "
             f"{r['restarts']}; repair_loop events {r['repair_loop_events']} (max streak "
             f"{r['repair_loop_max_streak']})")
    L.append("")

    s = res["sharing"]
    L.append("### Sharing")
    L.append(f"pulls {s['pulls']} (adopt {s['adopt_pulls']}), adopt restarts "
             f"{s['adopt_restarts']}, adopt_best {s['adopt_best']}, improvements on shared "
             f"chains {s['improvements_on_shared_chains']}, pool events {s['pool_events']}, "
             f"collapse events {s['collapse_events']}, group_watch {s['group_watch_events']}")
    if s["pool_series"]:
        L.append("pool (t, point, size, distinct): " + ", ".join(
            f"({x[0]}s {x[1]} {x[2]}/{x[3]})" for x in s["pool_series"][-8:]))
    if s["fleet_diversity"]:
        L.append("fleet diversity (t, scope, n, distinct, mean, min, alarm): " + ", ".join(
            f"({x[0]}s {x[1]} {x[2]}/{x[3]} {x[4]} {x[5]}{' ALARM' if x[6] else ''})"
            for x in s["fleet_diversity"][-8:]))
    for grp, gw in s["group_watch_last"].items():
        L.append(f"group_watch {grp} @{num(gw['t'], 1)}s: chains {gw['chains']} bests "
                 f"{gw['bests']}")
    L.append("")
    L.append("### Anomalies")
    L += [f"- {a}" for a in res["anomalies"]] or ["- none"]
    L.append("")
    return L


def move_table(moves) -> list[str]:
    rows = []
    for m in moves:
        rows.append([m["move"], num(m["proposals"]), pct(m["prop_share"] or 0, 1),
                     pct(m["cpu_share"] or 0, 1), num(m["us_per_prop"], 1),
                     pct(m["valid_rate"] or 0, 1), pct(m["accept_rate"] or 0, 1),
                     pct(m["neutral_rate"] or 0, 1), pct(m["uphill_rate"] or 0, 1, 2),
                     m["improved_chain"], m["improved_worker"],
                     num(m["chain_imp_per_cpu_h"], 1)])
    return table(["move", "proposals", "prop share", "cpu share", "us/prop", "valid",
                  "accept", "neutral", "uphill", "chain imps", "worker imps",
                  "chain imps/cpu-h"], rows)


def comparison(results) -> list[str]:
    """One line per run (the v8 / v9 comparison)."""
    L = ["## Comparison", ""]
    rows = []
    for r in results:
        ov = r["overview"].values()
        prop = sum(o["proposals"] for o in ov)
        cpu = sum(o["cpu_s"] or 0 for o in ov)
        acc = sum(o["accepted"] for o in ov)
        neu = sum(o["neutral"] for o in ov)
        best = min((o["best"] for o in ov if o["best"]), key=key, default=None)
        mix = ", ".join(f"{m['move'].split('.')[-1]} {pct(m['cpu_share'] or 0, 1, 0)}"
                        for m in r["moves"][:4])
        rs = r["restarts"]["summary"]
        nrs = sum(s["n"] for s in rs)
        imp_rs = sum(s["chain_improved"] for s in rs)
        wb_rs = sum(s["reached_worker_best"] for s in rs)
        rows.append([r["label"], sc(best), len([i for i in r["improvements"]
                                                if i["kind"] != "frontier"]),
                     num(prop), num(prop / cpu if cpu else None), pct(acc, prop),
                     pct(neu, prop), f"{nrs} / {imp_rs} / {wb_rs}", r["plateaus"]["n"],
                     num(r["plateaus"]["len_p90"]), mix])
    L += table(["run", "best", "worker bests", "proposals", "prop/cpu-s", "accept",
                "neutral", "restarts / chain improved / new worker best", "plateaus", "plateau p90",
                "CPU mix (top 4)"], rows)
    L.append("")
    return L


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("runs", nargs="+", help="run directories (or directories holding runs)")
    ap.add_argument("--out", help="output directory for analysis.md / analysis.json")
    ap.add_argument("--buckets", type=int, default=4, help="time buckets of the move table")
    ap.add_argument("--top", type=int, default=25, help="improvements listed in the markdown")
    ap.add_argument("--lineage-max", type=int, default=10000,
                    help="lineage ids kept per improvement in the JSON")
    ap.add_argument("--lineage-show", type=int, default=12,
                    help="lineage ids shown in the markdown")
    ap.add_argument("--quiet", action="store_true", help="do not print the markdown")
    args = ap.parse_args(argv)
    runs = find_runs(args.runs)
    if not runs:
        return 2
    results = []
    for path in runs:
        results.append(Run(path, args.buckets).analyse(args.lineage_max))
    L = ["# XORFlux run analysis", ""]
    if len(results) > 1:
        L += comparison(results)
    for res in results:
        L += render(res, args.top, args.lineage_show)
    text = "\n".join(L) + "\n"
    if args.out:
        out = Path(args.out)
    elif len(runs) == 1 and os.access(runs[0], os.W_OK):
        out = runs[0] / "analysis"
    else:
        out = Path("analysis")
    out.mkdir(parents=True, exist_ok=True)
    (out / "analysis.md").write_text(text, encoding="utf-8")
    (out / "analysis.json").write_text(json.dumps(results, indent=1, default=str),
                                       encoding="utf-8")
    if not args.quiet:
        sys.stdout.write(text)
    print(f"\nwrote {out / 'analysis.md'} and {out / 'analysis.json'}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
