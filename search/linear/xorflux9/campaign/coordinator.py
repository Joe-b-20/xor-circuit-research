"""Campaign coordinator: worker supervisor, global frontier, campaign pool, fleet diversity.

One coordinator process owns a run directory (``campaign.lock``).  It

* starts one worker subprocess per planned worker from the **frozen** source, with
  single-threaded numeric libraries and optional CPU pinning;
* every ``campaign.collect_seconds`` reads new lines of each ``workers/<id>/records.jsonl``,
  **re-verifies each new record independently** (file hash, binding, equivalence, cap, limit),
  updates the global (gates, depth) frontier per target and the campaign pool of distinct DAGs
  per frontier point, and writes ``status.json`` and ``pool/<target>.json``;
* every ``campaign.diversity_seconds`` logs ``fleet_diversity`` snapshots
  (``telemetry.metrics.diversity``) of the workers' best DAGs (``scope = "bests"``) and current
  chains (``scope = "chains"``), and raises ``collapse_alarm`` when the mean best-to-best Jaccard
  distance falls below ``campaign.collapse_distance`` (the forced-sharing failure mode in
  DESIGN.md section 1);
* handles a worker that exits early by ``campaign.on_worker_failure``: stop the campaign,
  continue without it, or restart it from its last checkpoint (at most
  ``campaign.max_worker_restarts`` times per worker and session);
* stops in stages: ``STOP`` file -> ``stop_grace_seconds`` -> SIGTERM -> ``terminate_grace_seconds``
  -> SIGKILL -> ``kill_grace_seconds``; then a final collection, status and lock release.
  SIGINT, SIGTERM and SIGHUP all start that sequence.

Events go to ``campaign.jsonl`` through the telemetry ``EventLog`` (``worker = "coord"``; formats
in ``telemetry/schema.md`` section 5): ``start`` / ``resume`` / ``stop``, ``frontier`` (``point``,
``by``, ``improvement``, ``record``, ``dag``, ``kind``, ``removed``, ``frontier``), ``pool`` (per
changed point), ``fleet_diversity``, ``collapse_alarm`` / ``collapse_cleared``, ``worker_start``,
``worker_exit``, ``worker_restart`` and ``record_rejected``; with ``campaign.watch`` (v9
prototype, default off) also ``group_watch`` next to each fleet_diversity snapshot.
"""
from __future__ import annotations

import json
import os
import signal
import subprocess
import sys
import time
import traceback
from pathlib import Path
from typing import Mapping

from ..config.schema import Knob, Section
from .checkpoint import (STOP_NAME, STOP_SIGNALS, CampaignLock, atomic_bytes, atomic_json, read_json,
                         read_jsonl, stop_requested, utc_now)
from .freeze import (PACKAGE_ROOT, THREAD_ENV, available_cpus, environment, frozen_settings, frozen_target,
                     verify_freeze)
from .records import check_record, circuit_values, dominates, load_backend, score
from .sharing import PoolBook

KNOBS = Section("campaign", "Coordinator: supervision, collection, diversity and freezing.", {
    "collect_seconds": Knob(2.0, "Seconds between record collections, pool updates and status.json "
                            "writes.", min=0.1),
    "collect_on_change": Knob(False, "Also collect as soon as a worker's records.jsonl grew "
                              "(one stat per worker per poll_seconds), not only every "
                              "collect_seconds: a new best reaches the pool, and adopt-on-improve "
                              "workers, within about poll_seconds instead of up to "
                              "collect_seconds (measured 2026-12-12, four paired 2-worker runs: "
                              "median lag of a new frontier point 1.0-1.5 s off, 0.17-0.28 s "
                              "on; table not kept). False: v8 timing.  Changes when the "
                              "pool file is written, nothing else."),
    "poll_seconds": Knob(0.2, "Supervisor loop sleep (reaction time to STOP, signals, worker "
                         "exits); also the polling interval of `stop --wait` and `--detach`.",
                         min=0.01),
    "diversity_seconds": Knob(60.0, "Seconds between fleet_diversity snapshots (the first one is "
                              "taken after two collections, so short runs have one).", min=1),
    "collapse_distance": Knob(0.05, "collapse_alarm when the mean pairwise Jaccard distance between "
                              "worker best DAGs of one target falls below this.", min=0, max=1),
    "watch": Knob(False, "Group watcher (v9 prototype, log only, opt-in): with each fleet_diversity "
                  "snapshot, log group_watch (per [[workers]] group: each worker's chain and best "
                  "Jaccard distance on helper values to its group's seeds and to the nearest other "
                  "worker) and append the value sets to watch/<group>.jsonl. Changes no search; "
                  "costs one chain.json read per worker per snapshot plus disk (2026-10-31 A/B: "
                  "it showed walks from one 168@5 seed 0.81-0.86 apart, and NIST's 119@5 holding "
                  "four workers within 0.22)."),
    "stop_grace_seconds": Knob(30.0, "After STOP, how long workers get to checkpoint and exit.", min=0),
    "terminate_grace_seconds": Knob(5.0, "After SIGTERM, how long before SIGKILL.", min=0),
    "kill_grace_seconds": Knob(2.0, "After SIGKILL, how long to wait for the exit status.", min=0),
    "pin_cpus": Knob(False, "Pin worker i to the i-th available logical CPU."),
    "allow_oversubscription": Knob(False, "Allow more workers than available logical CPUs."),
    "on_worker_failure": Knob("stop", "What a worker exiting before the campaign stops does. "
                              "stop: stop the campaign (fail fast). continue: keep the others "
                              "running. restart: restart it from its last checkpoint (records "
                              "are never lost), up to max_worker_restarts times.",
                              choices=("stop", "continue", "restart")),
    "max_worker_restarts": Knob(3, "on_worker_failure = restart: restarts allowed per worker and "
                                "session; one more failure stops the campaign.", min=0),
    "detach_wait_seconds": Knob(30.0, "run/resume --detach: how long the launcher waits for the "
                                "detached coordinator to own the run directory before returning.",
                                min=0),
    "freeze_tests": Knob(False, "Include xorflux9/tests in the frozen source copy."),
    "freeze_attempts": Knob(3, "Times the source copy is redone when a file changes during it.",
                            min=1),
    "freeze_retry_seconds": Knob(1.0, "Wait between source copy attempts.", min=0),
    "git_status": Knob(True, "Run `git status --porcelain` at freeze time to record whether the "
                       "source tree was dirty (HEAD is read from .git without git)."),
    "run_frozen": Knob(True, "Execute the frozen source copy (reproducible). false runs the live "
                       "package; development only."),
})


# --------------------------------------------------------------------------------------------
# Collection: records -> frontier -> pool
# --------------------------------------------------------------------------------------------
def improvement_id(ref) -> str | None:
    """The worker improvement (dossier) id a record's ``ref`` names, else None.

    The engine gives a record made for an improvement its dossier id ``<worker>-NNNNNN`` as
    ``ref``; sampled DAGs (``<worker>:it<N>``) and seeds (``<worker>:seed``) contain a ':'.
    """
    return ref if isinstance(ref, str) and ref and ":" not in ref else None


class Collector:
    """Turns worker records into the verified global frontier and campaign pool.

    Independent of processes, so tests feed it synthetic record directories.  ``log`` is the
    telemetry ``EventLog`` (anything with ``write(ev, **fields)``).
    """

    def __init__(self, run_dir: Path, plan: Mapping, backend, targets: Mapping, per_point: int,
                 log, collapse_distance: float):
        self.run_dir = Path(run_dir)
        self.plan = plan
        self.backend = backend
        self.targets = targets
        self.log = log
        self.collapse_distance = collapse_distance
        self.specs = {w["id"]: w for w in plan["workers"]}
        self.offsets = {wid: 0 for wid in self.specs}
        self.frontier: dict[str, dict[tuple[int, int], dict]] = {key: {} for key in plan["targets"]}
        self.book = PoolBook(self.run_dir, per_point)
        self.counts = {key: 0 for key in plan["targets"]}
        self.rejected = 0
        self.collapsed: dict[str, bool] = {}
        self.diversity: dict[str, dict] = {}
        self.watch = False              # campaign.watch (set by the coordinator)
        self._seed_cache: dict[str, list[frozenset]] = {}

    def collect(self, announce: bool = True) -> int:
        """Read, verify and merge new records; returns how many were accepted.

        ``announce=False`` (first pass of a resumed session) rebuilds state without re-emitting
        events for points already announced in an earlier session.
        """
        verified = []
        for wid, spec in self.specs.items():
            lines, self.offsets[wid] = read_jsonl(self.run_dir / "workers" / wid / "records.jsonl",
                                                  self.offsets[wid])
            for entry in lines:
                if "path" not in entry:      # torn-line recovery markers
                    continue
                key = spec["target"]
                _, reason = check_record(self.run_dir, entry, spec, self.plan, self.backend,
                                         self.targets[key])
                if reason:
                    self.rejected += 1
                    self.log.write("record_rejected", by=wid, record=entry.get("path"), reason=reason)
                    continue
                verified.append((key, entry))
        # Merge in discovery order so a point found by two workers within one collection
        # interval is credited to whichever found it first.
        verified.sort(key=lambda item: item[1].get("t") or 0.0)
        for key, entry in verified:
            self.counts[key] += 1
            self._merge(key, entry, announce)
        for key in sorted(self.book.changes):
            changes = self.book.write(key, self.plan["targets"][key]["matrix_sha256"])
            if not announce:
                continue
            for point, change in sorted(changes.items()):
                size, distinct = self.book.point_size(key, point)
                self.log.write("pool", target=key, point=score(*point), size=size, distinct=distinct,
                               **change)
        return len(verified)

    def _merge(self, key: str, entry: Mapping, announce: bool) -> None:
        frontier = self.frontier[key]
        point = (entry["gates"], entry["depth"])
        if point not in frontier and not any(dominates(q, point) for q in frontier):
            removed = sorted(q for q in frontier if dominates(point, q))
            for q in removed:
                del frontier[q]
            frontier[point] = dict(entry)
            if announce:
                self.log.write("frontier", target=key, point=score(*point), by=entry["worker"],
                               group=entry.get("group"), kind=entry.get("kind"),
                               improvement=improvement_id(entry.get("ref")),
                               ref=entry.get("ref"), move=entry.get("move"), record=entry["path"],
                               dag=entry["dag_sha256"], found_t=entry.get("t"),
                               removed=[score(*q) for q in removed],
                               frontier=[score(*q) for q in sorted(frontier)])
        self.book.add(key, entry)

    def pending(self) -> bool:
        """True when some worker's records.jsonl holds bytes not collected yet (one stat per
        worker; ``campaign.collect_on_change``)."""
        for wid in self.specs:
            try:
                size = os.stat(self.run_dir / "workers" / wid / "records.jsonl").st_size
            except FileNotFoundError:
                continue
            if size > self.offsets[wid]:
                return True
        return False

    def frontier_summary(self) -> dict:
        """``{target: [{gates, depth, worker, improvement, path}]}`` for status.json."""
        return {key: [{"gates": g, "depth": d, "worker": e["worker"], "path": e["path"],
                       "improvement": improvement_id(e.get("ref"))}
                      for (g, d), e in sorted(points.items())]
                for key, points in self.frontier.items()}

    def fleet_diversity(self, announce: bool = True) -> dict:
        """Diversity of worker bests and chains per target, from ``workers/*/chain.json``."""
        out = {}
        for key in self.plan["targets"]:
            bests, chains, dags = {}, {}, set()
            for wid, spec in self.specs.items():
                if spec["target"] != key:
                    continue
                data = read_json(self.run_dir / "workers" / wid / "chain.json", {}) or {}
                if data.get("best_values") is not None:
                    bests[wid] = frozenset(data["best_values"])
                    dags.add(data.get("best_dag"))
                if data.get("chain_values") is not None:
                    chains[wid] = frozenset(data["chain_values"])
            best = self.backend.diversity(list(bests.values()))
            chain = self.backend.diversity(list(chains.values()))
            collapsed = len(bests) >= 2 and best["mean"] < self.collapse_distance
            out[key] = {"bests": best, "chains": chain, "distinct_best_dags": len(dags),
                        "workers": len(bests), "alarm": collapsed}
            if announce:
                for scope, data, members in (("bests", best, bests), ("chains", chain, chains)):
                    self.log.write("fleet_diversity", target=key, scope=scope, workers=list(members),
                                   alarm=collapsed and scope == "bests", **data)
                if collapsed != self.collapsed.get(key, False):
                    self.log.write("collapse_alarm" if collapsed else "collapse_cleared", target=key,
                                   mean=best["mean"], threshold=self.collapse_distance,
                                   distinct_best_dags=len(dags), workers=list(bests))
            self.collapsed[key] = collapsed
        self.diversity = out
        if self.watch and announce:
            self.group_watch()
        return out

    # ---- group watcher (campaign.watch; v9 prototype, log only) ------------------------------
    @staticmethod
    def _helpers(values, outputs) -> frozenset:
        """Helper values: neither an input (a unit vector) nor an output row."""
        return frozenset(v for v in values if v & (v - 1)) - outputs

    @staticmethod
    def _jd(a, b) -> float:
        """Jaccard distance (0 for two empty sets)."""
        union = len(a | b)
        return 1.0 - len(a & b) / union if union else 0.0

    def _group_seeds(self, wids) -> list[frozenset]:
        """Value sets of the distinct seed files of the workers ``wids``."""
        seeds, seen = [], set()
        for wid in wids:
            seed = self.specs[wid].get("seed") or {}
            sha = seed.get("sha256")
            if seed.get("kind") != "file" or sha in seen or sha not in self.plan.get("seeds", {}):
                continue
            seen.add(sha)
            circuit = read_json(self.run_dir / self.plan["seeds"][sha]["snapshot"], {}) or {}
            if circuit.get("gates") is not None:
                target = self.targets[self.specs[wid]["target"]]
                n = getattr(target, "n_inputs", None) or target.n      # (test stubs have n)
                seeds.append(frozenset(circuit_values(circuit, n)))
        return seeds

    def group_watch(self) -> None:
        """One ``group_watch`` event per worker group and one line per worker appended to
        ``watch/<group>.jsonl`` (chain and best value sets).  Log only."""
        groups: dict[str, list[str]] = {}
        for wid, spec in self.specs.items():
            groups.setdefault(spec.get("group") or "", []).append(wid)
        (self.run_dir / "watch").mkdir(exist_ok=True)
        for group, wids in groups.items():
            key = self.specs[wids[0]]["target"]
            outputs = frozenset(r for r in self.targets[key].rows if r & (r - 1))
            if group not in self._seed_cache:
                self._seed_cache[group] = [self._helpers(s, outputs)
                                           for s in self._group_seeds(wids)]
            seeds = self._seed_cache[group]
            chains, bests, raw = {}, {}, {}
            for wid in wids:
                data = read_json(self.run_dir / "workers" / wid / "chain.json", {}) or {}
                if data.get("chain_values") is not None:
                    chains[wid] = self._helpers(data["chain_values"], outputs)
                if data.get("best_values") is not None:
                    bests[wid] = self._helpers(data["best_values"], outputs)
                raw[wid] = data
            rows = []
            for wid in wids:
                row = {"worker": wid}
                for name, sets in (("chain", chains), ("best", bests)):
                    if wid not in sets:
                        continue
                    s = sets[wid]
                    row[name + "_gates"] = len(s) + len(outputs)
                    if seeds:
                        row[name + "_seed"] = round(min(self._jd(s, x) for x in seeds), 4)
                    others = [self._jd(s, sets[o]) for o in sets if o != wid]
                    if others:
                        row[name + "_peer"] = round(min(others), 4)
                rows.append(row)
            summary = {}
            for name, sets in (("chains", chains), ("bests", bests)):
                members = list(sets)
                ds = [self._jd(sets[a], sets[b]) for i, a in enumerate(members)
                      for b in members[i + 1:]]
                if ds:
                    summary[name] = {"mean": round(sum(ds) / len(ds), 4), "min": round(min(ds), 4),
                                     "max": round(max(ds), 4), "pairs": len(ds)}
            self.log.write("group_watch", group=group, target=key, workers=rows, **summary)
            stamp = utc_now()
            with open(self.run_dir / "watch" / f"{group or 'default'}.jsonl", "a",
                      encoding="utf-8") as fh:
                for wid in wids:
                    data = raw[wid]
                    fh.write(json.dumps({"utc": stamp, "worker": wid, "t": data.get("t"),
                                         "steps": data.get("steps"),
                                         "chain": data.get("chain_values"),
                                         "best": data.get("best_values")},
                                        separators=(",", ":")) + "\n")


# --------------------------------------------------------------------------------------------
# Supervisor
# --------------------------------------------------------------------------------------------
class Coordinator:
    """Runs (or resumes) a frozen campaign until its duration, a STOP, a signal or a failure.

    ``seconds``: None takes the plan duration (None there = until stopped); ``math.inf`` runs
    until stopped whatever the plan says (``--seconds 0``).
    """

    def __init__(self, run_dir: str | Path, resume: bool = False, seconds: float | None = None,
                 backend=None):
        self.run_dir = Path(run_dir).resolve()
        self.plan = verify_freeze(self.run_dir)
        self.backend = backend or load_backend(self.plan["backend"])
        self.settings = frozen_settings(self.run_dir, self.plan["campaign_settings"],
                                        self.backend.schema(), self.plan["campaign_settings_sha256"])
        self.cfg = self.settings.view("campaign")
        self.resume = resume
        seconds = seconds if seconds is not None else self.plan.get("duration")
        self.seconds = None if seconds == float("inf") else seconds
        if self.seconds is not None and not self.seconds > 0:
            raise ValueError("duration must be positive")
        has_checkpoints = any((self.run_dir / "workers").glob("*/checkpoint.json"))
        if has_checkpoints and not resume:
            raise ValueError("this run has checkpoints; continue it with `xorflux9 resume`")
        self.targets = {key: frozen_target(self.run_dir, self.plan, key, self.backend)
                        for key in self.plan["targets"]}
        self.specs = {w["id"]: w for w in self.plan["workers"]}
        self.lock = CampaignLock(self.run_dir)
        self.children: dict[str, subprocess.Popen] = {}
        self.cpus: dict[str, int | None] = {}
        self.restarts: dict[str, int] = {}
        self.returncodes: dict[str, int | None] = {}
        self.interrupted: str | None = None

    # ---- helpers ---------------------------------------------------------------------------
    def _source_root(self) -> Path:
        frozen = self.run_dir / "source"
        return frozen if self.cfg.run_frozen and (frozen / "xorflux9").is_dir() else PACKAGE_ROOT.parent

    def _check_cpus(self) -> list[int]:
        cpus = available_cpus()
        count = len(self.plan["workers"])
        if count > len(cpus) and not self.cfg.allow_oversubscription:
            raise ValueError(f"{count} workers but only {len(cpus)} CPUs are available now")
        if self.cfg.pin_cpus and count > len(cpus):
            raise ValueError("campaign.pin_cpus needs one available CPU per worker")
        return cpus

    def _previous_t(self) -> float:
        """Campaign time reached so far: the largest ``t`` in the coordinator's and the workers'
        status files.  After a coordinator crash its own status lags behind the workers', and
        the campaign clock must never run backwards across sessions."""
        paths = [self.run_dir / "status.json", *self.run_dir.glob("workers/*/status.json")]
        times = [(read_json(p, {}) or {}).get("t") for p in paths]
        return max((float(t) for t in times if isinstance(t, (int, float))), default=0.0)

    def _archive(self, paths, destination: Path) -> None:
        # Old failures stay readable, but the live error files are unambiguous.
        for path in paths:
            if path.exists():
                atomic_bytes(destination / path.relative_to(self.run_dir), path.read_bytes())
                path.unlink()

    def _spawn(self, spec: Mapping, token: str, log) -> dict:
        wid = spec["id"]
        worker_dir = self.run_dir / "workers" / wid
        worker_dir.mkdir(parents=True, exist_ok=True)
        cpu = self.cpus.get(wid)
        command = [sys.executable, "-P", "-m", "xorflux9", "_worker", str(self.run_dir), wid, token]
        if cpu is not None:
            command += ["--cpu", str(cpu)]
        source = str(self._source_root())
        env = {**os.environ, **THREAD_ENV, "PYTHONUNBUFFERED": "1", "PYTHONDONTWRITEBYTECODE": "1",
               "PYTHONPATH": os.pathsep.join(p for p in (source, os.environ.get("PYTHONPATH")) if p)}
        with (worker_dir / "launch.log").open("ab") as output:
            output.write(f"--- {utc_now()} session {token} pid {os.getpid()}\n".encode())
            output.flush()
            child = subprocess.Popen(command, stdin=subprocess.DEVNULL, stdout=output, stderr=output,
                                     env=env, cwd=str(self.run_dir))
        self.children[wid] = child
        log.write("worker_start", worker_id=wid, pid=child.pid, cpu=cpu,
                  restart=self.restarts.get(wid, 0))
        return {"worker": wid, "pid": child.pid, "cpu": cpu, "command": command, "pythonpath": source,
                "restart": self.restarts.get(wid, 0), "started_utc": utc_now()}

    def _on_exit(self, wid: str, child, token: str, log) -> bool:
        """A worker exited while the campaign runs; True when it was restarted.

        Raises RuntimeError when the policy (or an exhausted restart allowance) stops the
        campaign; returns False when the campaign continues without it.
        """
        error = read_json(self.run_dir / "workers" / wid / "error.json")
        message = error.get("message") if error else None
        done = self.restarts.get(wid, 0)
        log.write("worker_exit", worker_id=wid, returncode=child.returncode, error=message,
                  restarts=done)
        policy = self.cfg.on_worker_failure
        if policy == "continue":
            return False
        if policy == "restart" and done < self.cfg.max_worker_restarts:
            self.restarts[wid] = done + 1
            self._archive([self.run_dir / "workers" / wid / "error.json"],
                          self.run_dir / "errors" / token / f"restart-{wid}-{done + 1}")
            log.write("worker_restart", worker_id=wid, restart=done + 1,
                      max_restarts=self.cfg.max_worker_restarts, returncode=child.returncode,
                      error=message)
            return True
        detail = f" after {done} restarts" if policy == "restart" else ""
        raise RuntimeError(f"worker {wid} exited with code {child.returncode}{detail}"
                           + (f": {message}" if message else ""))

    def _shutdown(self, token: str, reason: str) -> list[dict]:
        atomic_json(self.run_dir / STOP_NAME, {"owner_token": token, "reason": reason,
                                               "requested_utc": utc_now()})
        forced = []
        for stage, grace in (("stop", self.cfg.stop_grace_seconds),
                             ("terminate", self.cfg.terminate_grace_seconds),
                             ("kill", self.cfg.kill_grace_seconds)):
            living = {wid: c for wid, c in self.children.items() if c.poll() is None}
            if not living:
                break
            for wid, child in living.items():
                if stage == "terminate":
                    child.terminate()
                elif stage == "kill":
                    child.kill()
                if stage != "stop":
                    forced.append({"worker": wid, "action": stage})
            deadline = time.monotonic() + grace
            while any(c.poll() is None for c in living.values()) and time.monotonic() < deadline:
                time.sleep(min(self.cfg.poll_seconds, grace))
        self.returncodes = {wid: c.poll() for wid, c in self.children.items()}
        return forced

    def _status(self, collector: Collector, phase: str, log, started: float, token: str, **extra) -> None:
        workers = {}
        for wid in collector.specs:
            child = self.children.get(wid)
            status = read_json(self.run_dir / "workers" / wid / "status.json", {}) or {}
            workers[wid] = {"pid": child.pid if child else None,
                            "alive": child is not None and child.poll() is None,
                            "returncode": child.poll() if child else None,
                            "restarts": self.restarts.get(wid, 0),
                            "phase": status.get("phase"), "steps": status.get("steps"),
                            "best": status.get("best"), "updated_utc": status.get("updated_utc")}
        atomic_json(self.run_dir / "status.json", {
            "phase": phase, "name": self.plan["name"], "run_id": self.plan["run_id"],
            "owner": self.lock.owner, "session": token, "t": log.now(), "updated_utc": utc_now(),
            "elapsed_seconds": time.monotonic() - started, "duration": self.seconds,
            "workers": workers, "frontier": collector.frontier_summary(),
            "pool": {key: collector.book.summary(key) for key in self.plan["targets"]},
            "records": collector.counts, "rejected": collector.rejected,
            "diversity": collector.diversity, **extra}, pretty=True)

    def _on_signal(self, signum, frame) -> None:
        self.interrupted = f"signal {signal.Signals(signum).name}"

    # ---- main loop -------------------------------------------------------------------------
    def run(self) -> int:
        """Supervise until done; returns 0 on a clean stop, 1 on any failure."""
        cpus = self._check_cpus()
        t_offset = self._previous_t() if self.resume else 0.0
        owner = self.lock.acquire(self.run_dir.glob("workers/*/status.json"))
        token = owner["token"]
        started = time.monotonic()
        # Campaign time continues across sessions: t0 is the monotonic value at which t = 0, and
        # every process of this session (workers included, via the session file) shares it.
        t0 = started - t_offset
        session_path = self.run_dir / "sessions" / f"{token}.json"
        session = {"token": token, "owner": owner, "resume": self.resume, "seconds": self.seconds,
                   "started_utc": utc_now(), "t0": t0, "t_offset": t_offset,
                   "workers": []}
        try:
            atomic_json(session_path, session, pretty=True)
            log = self.backend.event_log(self.run_dir / "campaign.jsonl", self.settings, t0)
            collector = Collector(self.run_dir, self.plan, self.backend, self.targets,
                                  self.settings["sharing.pool_per_point"], log, self.cfg.collapse_distance)
            collector.watch = self.cfg.watch
            collector.book.keep = self.settings["sharing.pool_keep"]
        except BaseException:
            self.lock.release()  # nothing started yet; never leave a lock behind
            raise
        previous = {s: signal.signal(s, self._on_signal) for s in STOP_SIGNALS}
        failure, reason, forced = None, "duration elapsed", []
        try:
            self._archive([self.run_dir / "error.json", *(self.run_dir / "workers").glob("*/error.json")],
                          self.run_dir / "errors" / token)
            if self.resume:
                collector.collect(announce=False)
            log.write("resume" if self.resume else "start", session=token, seconds=self.seconds,
                      workers=len(self.plan["workers"]), records=sum(collector.counts.values()),
                      run_id=self.plan["run_id"], source_hash=self.plan.get("source_manifest_sha256"),
                      settings_digest=self.settings.digest(), t_offset=t_offset, env=environment())
            for spec in self.plan["workers"]:
                self.cpus[spec["id"]] = cpus[spec["ordinal"] % len(cpus)] if self.cfg.pin_cpus else None
                session["workers"].append(self._spawn(spec, token, log))
            atomic_json(session_path, session, pretty=True)
            next_collect = time.monotonic()
            next_diversity = next_collect + min(self.cfg.diversity_seconds, self.cfg.collect_seconds * 2)
            exited: set[str] = set()
            while True:
                if self.interrupted:
                    reason = self.interrupted
                    break
                stop = stop_requested(self.run_dir, token)
                if stop:
                    reason = f"stop requested: {stop.get('reason', '')}"
                    break
                if self.seconds is not None and time.monotonic() - started >= self.seconds:
                    break
                for wid, child in list(self.children.items()):
                    # Ctrl-C reaches the whole process group: a worker may exit before our own
                    # handler's flag is seen; that is a stop, not a failure.
                    if self.interrupted:
                        break
                    if wid in exited or child.poll() is None:
                        continue
                    if self._on_exit(wid, child, token, log):
                        session["workers"].append(self._spawn(self.specs[wid], token, log))
                        atomic_json(session_path, session, pretty=True)
                    else:
                        exited.add(wid)
                if len(exited) == len(self.children):
                    raise RuntimeError("every worker has exited")
                now = time.monotonic()
                if now >= next_collect:
                    collector.collect()
                    self._status(collector, "running", log, started, token)
                    next_collect = time.monotonic() + self.cfg.collect_seconds
                elif self.cfg.collect_on_change and collector.pending():
                    collector.collect()          # pool and events now; status.json on schedule
                if now >= next_diversity:
                    collector.fleet_diversity()
                    next_diversity = time.monotonic() + self.cfg.diversity_seconds
                time.sleep(self.cfg.poll_seconds)
        except BaseException as exc:  # noqa: BLE001 - always shut down and record why
            failure = {"type": type(exc).__name__, "message": str(exc), "traceback": traceback.format_exc()}
            reason = "coordinator failure"
        finally:
            forced = self._shutdown(token, reason)
            if forced and failure is None:
                failure = {"type": "ForcedShutdown", "message": "some workers did not stop in time",
                           "actions": forced}
            bad = {wid: code for wid, code in self.returncodes.items() if code != 0}
            if bad and failure is None:
                failure = {"type": "WorkerFailure", "message": f"workers failed: {bad}", "returncodes": bad}
            try:
                collector.collect()
                collector.fleet_diversity()
            except Exception as exc:  # noqa: BLE001
                if failure is None:
                    failure = {"type": type(exc).__name__, "message": str(exc),
                               "traceback": traceback.format_exc()}
            if failure:
                atomic_json(self.run_dir / "error.json", failure, pretty=True)
            log.write("stop", session=token, reason=reason, returncodes=self.returncodes,
                      restarts=self.restarts, forced=forced,
                      error=failure["message"] if failure else None)
            session.update({"finished_utc": utc_now(), "elapsed_seconds": time.monotonic() - started,
                            "stop_reason": reason, "returncodes": self.returncodes, "forced": forced,
                            "restarts": self.restarts, "error": failure})
            atomic_json(session_path, session, pretty=True)
            self._status(collector, "failed" if failure else "stopped", log, started, token,
                         stop_reason=reason, error=failure)
            if hasattr(log, "close"):
                log.close()
            self.lock.release()
            for signum, handler in previous.items():
                signal.signal(signum, handler)
        if failure:
            print(f"campaign stopped with an error: {failure['message']}", file=sys.stderr)
        return 1 if failure else 0


def run_coordinator(run_dir: str | Path, resume: bool = False, seconds: float | None = None) -> int:
    """Entry point of ``python -m xorflux9 _coordinator`` (after re-exec into the frozen source)."""
    return Coordinator(run_dir, resume=resume, seconds=seconds).run()
