# xorflux9 design

One search method for small (then shallow) XOR circuits of any GF(2) linear map, from a
handful of inputs to 64+ inputs and a thousand gates. This file is the developer reference:
the contract every module follows, kept in step with the code. Read it before editing code; the
user guide is [search/linear/USAGE.md](../USAGE.md) and the method overview [search/linear/HOW-IT-WORKS.md](../HOW-IT-WORKS.md).

`xorflux9` is XORFlux v9: v8's search (`search/linear/xorflux/`, kept unchanged as the
reference) with the value-set kernel, the proposal bodies of `walk.remove1`, `walk.expand`,
`lns.rebuild` and `depth.repair` and the depth-3 scan also in C++
([V9-ARCHITECTURE.md](V9-ARCHITECTURE.md), [native/README.md](native/README.md)). Without the
C++ extension the Python kernel runs and gives the same trajectories. The search options v9
adds are all off by default (sections 2 and 6.2); what is not done or not measured is in
section 8.

## 1. What the evidence says

Three studies of earlier versions (framework campaigns, historical runs, kernel profiling; see
[search/linear/HISTORY.md](../HISTORY.md) and the reports in
[search/linear/versions/v6-xorsearch/docs/evidence/](../versions/v6-xorsearch/docs/evidence/)) fixed these
decisions.

| Finding | Number | Decision |
|---|---|---|
| Walk produced nearly every historical record | every 88 and 91@4 came from walk; 736 walk vs 22 LNS improvements in the July–August archive | Walk (remove + exact repair) is the main move |
| v2 LNS / v2 walk led the generic framework | 9 and 8 of 29 strict improvements, from 13.6% of CPU | LNS with deadline-aware rebuild is the second move |
| 10 of 17 engines never improved anything | 986 of 1,871 CPU-h | No BP-as-move or constructors-as-moves; the v3 structural kernels were removed after the 2026-10-28 campaigns (≤ 0.11× the average weighted yield per CPU) |
| Engines kept stale private trajectories | 59% of engine slots ≥5 gates behind the worker best | One trajectory per worker; every move acts on it |
| Fresh starts on a new best pay off fast | 15 of 29 improvements within ≤374 iterations of a fresh start | Burst phase after every new best |
| Long trajectories broke every long plateau | all 6 plateau breaks came from 2.5–24 h old chains | Nothing from outside resets a running chain |
| Fresh constructor roots found new basins | 7 of 58 naive roots reached 88; median 2,234 s | Restart from fresh randomized roots when stalled |
| Forced sharing collapsed diversity | Jul 14 depth cascade (continuous reseeding); FOX Mu8 10 workers on 4 DAGs while 90 DAGs existed | Pull-on-stall sharing of distinct elites, never forced adoption |
| Depth slack then repair cut gates | 129/7→128/10→128/7 in 0.14 h; capped Joltik stuck 75 h | Soft depth cap during search, depth repair before recording |
| Old kernels recomputed everything | walk 0.4 it/s on FOX Mu8 | Incremental triple-index core: 119 walk it/s, 285 LNS it/s |
| Improvements could not be attributed | 89@4 not attributable; no RNG at discovery | Every improvement gets a dossier with move trace, state before/during/after and replay seed |

## 2. The method

Each worker runs one **chain**: a current value set held by the incremental core, built at the
objective's *search* cap (the real cap plus the soft slack). A loop picks a move, the move edits
the chain speculatively, the engine scores the result and keeps or undoes it.

```
seed or root ──► chain ──► pick move (scheduler, phase weights)
                   ▲            │
                   │            ▼
                   │      propose: edit state in a journal, return Proposal (trace + journal)
                   │            │
                   │            ▼
                   │      score (gates, depth) ─► accept? (acceptance policy) ─ no ─► rollback
                   │            │ yes
                   │            ▼
                   │      new chain best? ─► new worker best / frontier point within the real
                   │            │            cap? ─► dossier + verified record; phase = burst
                   │            ▼
                   └──── plateau tracker, restart controller (stall ► fresh root | elite |
                         shared | best), checkpoint, epoch metrics
```

**Phases** (only weights change; the loop is the same):
- `burst`: right after any new chain best (and every restart). `phase.burst_budget` proposals
  run the local moves near uniformly from the new best.
- `plateau`: the default. Adaptive weights; neutral moves accepted.
- `repair`: the chain beats the worker best on gates but exceeds the real depth cap. Depth-repair
  moves get `phase.repair_share` of the selection until the chain fits or the budget ends.

**Restarts**: when the chain best has not improved for `restart.stall_seconds` (or
`stall_work` / `stall_proposals`), or the chain's root has run `restart.root_seconds`, the chain
restarts from a fresh randomized constructor root, a distinct elite of the worker archive, a
distinct elite of the campaign pool or the worker best (weights `restart.w_*`). Timers scale with
circuit size above `restart.size_ref` gates; a chain holding the worker best gets
`incumbent_factor` more time. The seconds timers were calibrated at v8's speed; v9 adds counted
equivalents (`restart.root_proposals`, `restart.proposals_size_exponent`,
`scheduler.half_life_proposals`; all off by default) and the `v9` profile switches to them
(section 6.1).

**Repair-loop breaker** (v9, opt-in, `restart.repair_loop`, default 0). An expired repair
reverts the chain to the worker best (`phase.repair_revert`). A revert is a restart, and a
restart resets the stall and root timers, so a chain that keeps finding the same too-deep
chain best (fewer gates than the worker best, deeper than the cap: the soft slack's purpose)
and keeps failing to repair it reverts forever and never reaches a stall restart. Measured on
the 2026-10-31 runs: 3,341 of 3,471 restarts were `repair_expired` reverts; one worker reverted
to the same 102@7 circuit 1,684 times in 7.6 h with no new best. With `repair_loop = N` the
engine counts expired repairs in a row that revert to the same worker best (keyed by its value
set; a new worker best starts a new streak); past N, an expiry restarts through the normal
restart sources (reason `repair_loop`, after a `repair_loop` event; counter `repair_loops` in
epochs) instead of reverting again: what a stall restart would have done had the reverts not
kept resetting the timers. The soft slack itself is untouched (dropping it per chain would mean
rebuilding the state and the configured native move bodies at another cap); the first N
reverts behave as in v8, and if no restart source is usable the v8 revert happens. The streak
is a count of events, so it replays; it is checkpointed (`repair_loop`, only while on). Test:
`tests/test_v9_repair_loop.py` (a chain forced into the loop: off, every expiry reverts to the
same circuit; on, exactly N reverts, then restarts from other sources; identical to off until
the triggering expiry). N has not been benchmarked.

**Foundation restarts** (v9, opt-in, `restart.w_foundation`, default 0; never a last resort at
weight 0; ported from branch phase-2026-11-09): the donor is the worker best
or, with probability `restart.foundation.elite_p`, a distinct archive elite. Its level-1 set L
(weight-2 values; weight-2 rows always belong) is perturbed by `swap_pairs` (members out, random
*useful* pairs in: two inputs together in some row) and `drop_pairs`, giving the allowed set A. A
root with level-1 set within A comes from the first of `restart.foundation.constructors` that
completes under the restriction (`construct.build_restricted_root`: `l1tree` builds each row over
pairs of A and inputs, the port of the 2026-11-02 `l1root.py`; the other constructors run with
their forbidden-pair recipes dropped); none completing makes the source fail like any other
(`foundation_failed`). The new chain is pinned: its ValueSet carries `restrict_level1(A)` (`add`
refuses, `repair_candidates` never offers, a weight-2 value outside A; removals are free), every
state the engine rebuilds while pinned gets it too, checkpoints carry the pin
(`foundation_pin`, only while pinned) and dossiers record A for replay. At the first periodic
check after `pin_proposals` proposals the restriction is lifted (`foundation_unpin` event); a
restart before that ends it early (reason `restart`). Unpinned states pay one attribute test per
`add` and per `repair_candidates`. Evidence both ways: 2026-11-02 foundations study (prototype,
MixColumns cap 4: the 89's level-1 set held fixed re-found 89@4 in 9 of 13 runs; NIST's gave 90
in 11 of 11; one pair swapped gave at best 92-93) against the 2026-11-09 benchmarks of this
in-engine source (`research/phase-2026-11-09/REPORT-2026-11-09.md` section 5 on branch
phase-2026-11-09: swap_pairs 2, pin 150,000 proposals, no demonstrated benefit on MixColumns cap
4, a slight cost on InvMixColumns cap 5 where restricted roots start at 177-199 gates; the
zero-swap control was never run). Notes:
`research/phase-2026-11-09/foundation-restart/IMPLEMENTATION.md` (same branch).

**Sharing**: workers save verified records. The coordinator keeps a campaign pool of distinct
verified DAGs per frontier point. Workers pull from it only when they restart (`sharing.mode =
"pull"`, the default; `"off"` disables sharing), never mid-chain.

**v9 prototype options** (2026-10-31, `search/linear/HISTORY.md` "v9 prototype", diff in
`circuits/aes-invmixcolumns/logs/aes-invmixcolumns-xor118-depth5/v9-prototype.diff`), each off by
default and independent of the others:

- *Adopt-on-improve* (`sharing.adopt_seconds`, the prototype's wall-clock trigger, or
  `sharing.adopt_proposals`, a replayable trigger added in v9): at a periodic check (so between
  proposals) the engine asks `Pool.better(worker_key, exclude, rng)` for a pooled circuit
  feasible under the worker's real cap and strictly better than its worker best, within
  `sharing.scope`, and restarts from it at once (restart reason `adopt`, source `shared`, root
  `adopt: true`; the `pull` event has `adopt: true`; the circuit becomes the worker best through
  `adopt_best`). The checkpoint carries the next check (`adopt`: `wait_s`, `next_it`) only while
  the option is on. This is the forced adoption that section 1 warns against, narrowed to strictly
  better circuits. Evidence both ways, A/B of 10 workers a side: InvMixColumns cap 5 from our
  168@5, adopt reached 118@5 (control 121@5); MixColumns cap 4, adopt put every worker on
  NIST's 90@4 within seconds and stayed there while the control found 89@4 in 15 minutes.
- *Archive sampling past the record cap* (`engine.archive_past_cap`): after
  `records_per_point` distinct DAGs at the worker-best point, every `record_stride`-th kept
  state there is still offered to the archive (origin `sample<chain>`), with no record file.
  Only tested bundled with adopt-on-improve.
- *Group watcher* (`campaign.watch`): log only; with each fleet_diversity snapshot a
  `group_watch` event per `[[workers]]` group (helper-value Jaccard distances of each worker's
  chain and best to the group's seeds and to the nearest peer) and `watch/<group>.jsonl`.

## 3. Package layout

Maps are read from `circuits/<map>/<map>.mat.txt` at the repository root. Next to the package,
in `search/linear/`: `campaigns/<map>.toml` (one campaign per map), `seeds/<map>/*.json` (the NIST
circuits those campaigns start from) and `runs/` (default place for run directories, git-ignored).

```
xorflux9/
  __init__.py, __main__.py     python3 search/linear/xorflux9 (or python3 -m xorflux9 from search/linear/)
  cli.py                       commands: run, resume, stop, status, plan, report, verify, config, map, quick
  DESIGN.md                    this file (the user guide is search/linear/USAGE.md)
  V9-ARCHITECTURE.md           what is in C++, the equivalence contract with v8, the benchmarks that exist
  examples/*.toml              campaign files showing features: fox_mu4, fox_mu8, three_targets, sharing_ab
  config/
    schema.py                  Knob / Section declarations, validation (single source of truth)
    settings.py                Settings: layered, validated, dotted access, provenance; TOML output
    registry.py                imports every module that declares KNOBS
    profiles/*.toml            default, quick, large, depth, v9 (counted search timers)
  core/
    valueset.py                ValueSet: incremental triple-index state (the hot kernel)
    native_state.py            NativeValueSet: the C++ kernel's Python face, its loader, the bridge for Python moves
    timed.py                   TimedValueSet: a ValueSet with per-input arrival levels and per-row deadlines (a target's `timing` entry)
    target.py                  Target model; maps from circuits/<map>/<map>.mat.txt, matrix text io, generators
    circuit.py                 Circuit model, independent verifier, normalise, DAG hash, JSON/NCFF io
    objective.py               Objective: score keys, caps, gate limits, soft slack, feasibility
    budget.py                  Budget: work counters + optional deadline, cheap gated clock checks
  moves/
    base.py                    Move protocol, Proposal, MoveContext, registry
    walk.py                    remove1 (remove one, exact repair), expand (remove1/add2)
    lns.py                     destroy operators (small, cone, big), injection, rebuild, peel
    rebuild.py                 rebuild strategies: greedy extract, deadline-aware beam on the triple index
    depth.py                   depth repair: deadline rebuild at a tighter cap
    structural.py              translate, cores (wrappers over the vendored v2 kernels)
    depth3.py                  depth-3 partition annealer (move and restart root)
    construct.py               root constructors: naive balanced, Paar, Boyar–Peralta, anneal3
  engine/
    loop.py                    Engine: the one search loop
    dossier.py                 improvements, records and dossiers (DossierMixin), replay metadata
    acceptance.py              threshold acceptance (neutral moves, bounded uphill steps)
    scheduler.py               move selection: fixed or adaptive (bandit) per phase
    archive.py                 elite archive with DAG dedup and diversity-aware eviction
    restart.py                 stall detection and restart source selection
    phase.py                   burst / plateau / repair controller
    polish.py                  own-depth polish of new points: exact branch and bound on removable helpers
    replay.py                  re-runs the proposal of a dossier from its replay block
  native/                      C++ kernel, native move bodies, depth-3 scan, build.py (native/README.md)
  telemetry/
    recorder.py                Recorder (worker) and EventLog (coordinator): events, ring, dossiers, epochs
    metrics.py                 diversity, plateau tracker, distances, circuit shape
    schema.md                  event and dossier formats
    report.py                  run directory → CSV tables + self-contained report.html
  campaign/
    freeze.py                  campaign TOML → plan (layered settings) → frozen run directory
    coordinator.py             process supervisor, record collection, global frontier, pool, fleet diversity
    worker.py                  worker process: Engine + checkpoints + status + records + pool
    sharing.py                 campaign pool files (coordinator) and the engine's Pool (pull/off)
    records.py                 record files, independent re-verification, the Backend seam
    checkpoint.py              atomic files, process identity, campaign lock, checkpoint envelopes
  vendor/                      copied v2 kernels used by structural.py
  tests/                       unittest suites, one per module, positive controls for each move, bench_*.py
  tests/data/                  test-only circuits and the reference verifier's recorded outputs
```

## 4. Interfaces

### 4.1 Configuration

Every tunable value is a `Knob` declared next to the code that reads it, in a module-level
`KNOBS` section (or a tuple of sections). Nothing tunable is a literal in an algorithm.

```python
from xorflux9.config.schema import Knob, Section
KNOBS = Section("moves.walk.expand", "Remove one helper, add two values (up to +1).", {
    "weight": Knob(0.6, "Prior scheduler weight in the plateau phase.", min=0),
    "victims": Knob(4, "Victims tried per proposal (v2 tried up to 4).", min=1),
    "head_fraction": Knob(0.5, "Share of first values taken by unlock count.", min=0, max=1),
})
```

`Knob(default, doc, min=, max=, choices=, kind=, nullable=)`: the default fixes the type (float
knobs accept ints); lists whose default holds one scalar type check every element; nullable
knobs accept null, written `"none"` in TOML and on `--set`. `Knob.constraint()` is the short
legal-values text shown by `config explain` and `config show`.

Layering, lowest to highest, with the origin label every value keeps:

```
default < profile:<name> < campaign < campaign:set < group:<name> < worker:<id> < cli
```

`Settings` validates types and ranges, rejects unknown keys with a suggestion, and records where
each value came from (`settings.origin("moves.walk.expand.weight")`). Code reads a subtree once:
`cfg = settings.view("moves.walk.expand"); cfg.weight`. `config.settings.to_toml(settings)` writes
settings back as a commented TOML profile (`config show`). `campaign.*` and
`sharing.pool_per_point` are coordinator knobs with one campaign-wide value. The resolved settings
and origins of every worker are frozen into its run directory.

### 4.2 Core kernel (`core/valueset.py`)

`ValueSet(n, targets, values, cap=None, pairsums=False)` keeps `U = inputs ∪ targets ∪ values`
with the triple index `tri[v] = {x ∈ U : v ⊕ x ∈ U}`, exact earliest levels, one **canonical
witness** parent per value (of the recipes achieving its level, the one with the smaller operand)
and witness children, plus an optional lazy pair-sum index. Because witnesses are canonical,
levels, the live DAG and its gate count are a pure function of (U, cap): undo is exact, a state
rebuilt from its sorted values is identical (checkpoints and replays store only the values), and
random choices replay regardless of history.

| Method | Meaning |
|---|---|
| `add(w, partners=None) -> bool` | insert w, update levels (one O(\|U\|) scan) |
| `remove(values) -> Undo` | remove, re-level only witness descendants; `undo.stuck` = now-unrealizable values |
| `restore(undo)` | exact inverse of the matching `remove` |
| `retain(keep) -> Undo` | remove every non-input, non-target value not in `keep` |
| `journal()`, `commit(j)`, `rollback(j)` | record a sequence of edits; keep it or undo it exactly |
| `trim()`, `peel(rng, budget)` | drop dead / stuck values; drop removable non-targets until 1-minimal |
| `ok()`, `depth()`, `size()`, `count()` | all targets realized; max target level; live gate count; O(1) realized count (= `size()` on a trimmed state, what the loop scores) |
| `live()`, `values()`, `key()` | live values; all non-input values (sorted); frozenset identity |
| `gates() -> (gates, outputs)` | live witness DAG in level order (`core.circuit.Circuit(n, gates, outputs)` is the circuit the verifier checks) |
| `repair_candidates(stuck, forbid)`, `valid_repairs(stuck, forbid)`, `unlocks(w, stuck)` | complete single-value repair enumeration |
| `strands(v, among=None) -> bool` | would removing v leave something unrealizable (cap-free, no state change); cheap screen used by `peel` and local peel |
| `extract(cost, rng, noise) -> values` | greedy top-down rebuild over U (cost classes); apply with `retain` |
| `enable_pairsums()`, `p2_sync()`, `p2_multi` | the lazy pair-sum index (walk repairs, \|U\| ≤ `engine.pairsums_max_values`): one pair or the pair count per sum, plus the pairs and adjacency of the sums with ≥ 2 representations (`p2_multi`), so a repair query visits only those neighbours and `add` finds a value's triples from its pairs; it syncs when the outermost journal opens, and queries inside a journal correct pending edits exactly, so a rolled-back speculative add costs nothing |
| `check()` | full invariant recomputation (tests and `debug.check_every`) |

Targets may be unit vectors (free outputs), repeated or zero; all are handled. Inputs are never
removed.

### 4.3 Moves (`moves/base.py`)

```python
class Move:
    name: str            # registry name, e.g. "walk.remove1"
    family: str          # "walk" | "lns" | "structural" | "depth" | "depth3"
    knobs: Section       # its KNOBS; self.cfg is its view
    def applicable(self, target, objective) -> str | None   # None if it can run here, else why not
    def propose(self, ctx: MoveContext) -> Proposal | None  # edit ctx.state speculatively
    def state(self) -> dict / load_state(self, d)           # move memory for checkpoints

@dataclass
class Proposal:
    move: str
    journal: Journal | None     # undo journal of edits applied to ctx.state (None: state untouched)
    trace: dict                 # what was done: components, parameters, removed, added, rebuild, ranks
    work: int = 0               # work units spent
    deterministic: bool = True  # False if a wall-clock budget influenced the result
```

`applicable` is asked once per engine (not per proposal), so moves that cannot work on a target
or cap (depth3 on wide rows, structural kernels on huge circuits) cost nothing.
`MoveContext` gives a move `state` (the chain's ValueSet), `target`, `objective`, `best_key`,
`rng` (the per-proposal `random.Random`), `cfg`, `budget`, `archive` (read-only), `phase`
and `settings`. A move must leave `ctx.state` either
unchanged (return None or a Proposal with `journal=None`) or trimmed with its edits in the
journal, and must not keep references to the state between calls. The engine undoes rejected
proposals with `state.rollback(journal)`.

`trace` keys are short and stable: `components` (ordered sub-operations such as
`["destroy.cone", "inject", "rebuild.deadline", "peel"]`), `params` (the effective parameters),
`removed`, `added` (value lists, capped by `telemetry.trace_values_max`), and move-specific fields
documented in the move's docstring. This is what an improvement dossier attributes.

### 4.4 Engine (`engine/loop.py`, `engine/dossier.py`)

```python
class Engine:
    def __init__(self, target, objective, settings, *, rng_seed, recorder, worker_id,
                 seed_circuit=None, pool=None, moves=None, state_factory=None,
                 construct=None, plateau_tracker=None): ...
    def on_record(self, callback)       # callback(record) -> verification summary | None
    def step(self) -> StepResult        # one proposal through accept/undo/record
    def run(self, stop: Callable[[], bool]) -> None
    def snapshot(self) -> dict          # it, work, chain, root, phase, cur, chain_best, worker_best, frontier
    def checkpoint(self) -> dict        # JSON-safe: chain values, bests, RNG, scheduler, acceptance,
                                        # phase, archive, restart, plateau tracker, moves, counters
    @classmethod
    def resume(cls, data, target, objective, settings, *, recorder, pool=None, ...) -> "Engine"
```

`StepResult` (slots dataclass): `it`, `move`, `phase`, `gates_before`/`depth_before`,
`gates_after`/`depth_after`, `valid`, `accepted`, `neutral`, `improved_chain`, `improved_worker`,
`work`. The engine owns the scheduler, acceptance, phase controller, archive and restart
controller, and calls the recorder. For a new worker best or frontier point it writes the
dossier through the recorder and hands the record to the `on_record` callbacks (the worker's
verifying `RecordWriter.save`); a callback answer with `ok` False reverts the improvement and
restarts the chain on a clean state. Before that, a point below the search cap (and a chain
start below it) is polished at its own depth: `engine/polish.py` removes the most helpers that
keep every row within that depth (exact branch and bound, `engine.record_polish_nodes`). The
chain's own free removals are judged at the search cap, where a removal usually deepens the
circuit, so 5 of 32 kept circuits recorded below their chain's cap had lost 1-2 gates.
With `engine.canonical_checkpoint` a checkpoint rebuilds
the chain from its sorted values, so a resumed engine continues exactly like the running one.
Taking a checkpoint has no effect on the running engine's trajectory, and an engine resumed
from it (through the campaign writer's sorted-key JSON, on either backend) continues exactly
like the uninterrupted one in replayable settings (section 7, `tests/test_v9_checkpoint_exact.py`).

Selection cost (`scheduler.cost`) is **seconds** by default: the measured time of a proposal is
the only unit comparable across moves (work units count different things per move). Each
proposal still replays exactly from its seed when its move is work-bounded; `scheduler.cost =
"work"` makes the whole trajectory, scheduler included, replayable.

Pool contract (what `pool=` must provide; `campaign/sharing.py:Pool` is the implementation):
`sample(exclude_keys, rng) -> elite | None` for the "shared" restart source, where `elite` is a
dict with `values` (sorted masks), `donor`, `record`, `dag_sha256`, `gates`, `depth`; and,
optionally, `better(worker_key, exclude_keys, rng) -> elite | None` (adopt-on-improve only; a
pool without it never triggers an adoption).
Records reach the pool through the `on_record` callbacks (the worker's `RecordWriter.save`).

### 4.5 Telemetry (`telemetry/recorder.py`, `telemetry/metrics.py`)

All files are UTF-8 JSONL or JSON in the worker directory (formats: `telemetry/schema.md`);
every event has `v`, `t` (seconds since campaign start, monotonic, continuing across resumes),
`utc`, `worker`, `it`, `ev`.

| Event | When | Key fields |
|---|---|---|
| `start` / `resume` / `stop` | process lifecycle | settings hash, seed, source hash, environment, owner token |
| `epoch` | every `telemetry.epoch_seconds` | per-move counters (proposals, valid, accepted, neutral, uphill, improved, work, cpu_s), per-combination counters, acceptance state, scheduler weights, chain/best score, plateau and diversity metrics |
| `improve` | new worker best or nondominated feasible point | id, kind (`gates`, `depth`, `frontier`), before/after score, move, components, phase, plateau age, root, dossier path, verified |
| `plateau` | a plateau closes | id, level, duration (it, s), proposals, neutral accepts, distinct states, drift, exit kind |
| `restart` | chain restarts | reason (incl. `adopt`), source (fresh/elite/shared/best/foundation), root (`adopt: true` for an adoption), donor, previous chain summary |
| `foundation_unpin`, `foundation_failed` | a foundation pin ends; a foundation root could not be built | chain best, level-1 set vs the allowed set; donor, perturbation, reason |
| `pull`, `pool_sample` | a restart drew a pooled elite (`adopt: true` on `pull`: adopt-on-improve) | record id, donor worker, point, pool version |
| `record` | a distinct DAG saved at an existing point | point, DAG hash |
| `followup` | `telemetry.followup_iterations` after an improvement | id, further improvements, plateau length so far |
| `move`, `phase`, `warn`, `verify_fail`, `root_failed` | moves left out at start (inapplicable / zero weight), phase changes, dead moves, rejected records, failed roots | |

Each `improve` writes `dossiers/<id>.json`: worker, wall and campaign time, iteration, chain and
root, lineage, score before/after, the proposal trace, values before and after (per
`telemetry.dossier_detail`), the last `telemetry.ring_size` proposals, state metrics before the
move, shape after, the replay block (seed and what exact replay needs) and the verification.

The engine computes metrics and assembles dossiers; the recorder owns formats, files, the ring
buffer, counters and timing:

```python
class Recorder:                                   # telemetry/recorder.py
    def __init__(self, directory, worker_id, settings=None, clock=None, *,
                 t0=None, wall=None, process_time=None): ...   # t0: shared campaign start
    def begin(self, kind: str, info: dict) -> None          # "start" | "resume"
    def proposal(self, rec: dict) -> None                   # every proposal; O(1)
        # rec: it, move, accepted, neutral, d_gates, d_depth, gates, depth, work, components
        #      [, valid, uphill, improved_chain, improved_worker, cpu_s, phase]
    def improvement(self, dossier: dict, verify=None) -> str
        # assigns id, writes the dossier, calls verify(id) (the worker's verifying record
        # save), rewrites the dossier with the verdict, then writes the improve event
    def set_epoch_source(self, source) -> None              # engine.epoch_fields for the final epoch
    def chain_id(self) -> str | None                        # current chain id, labels records
    def event(self, ev: str, **fields) -> None
    def epoch_due(self) -> bool;  def epoch(self, fields: dict) -> None
    def ring(self) -> list[dict];  def now(self) -> float
    def checkpoint(self) -> dict;  def restore(self, data) -> None
    def close(self, reason="normal", **fields) -> None      # writes the stop event

class NullRecorder(Recorder): ...      # no files; same API (tests, benchmarks)
class EventLog:                        # campaign.jsonl: write(ev, it=None, **fields), now(), close()

# telemetry/metrics.py
def jaccard_distance(a, b) -> float
def diversity(sets, *, max_pairs=None, basin_radius=None, basin_sample=None, seed=None) -> dict
class PlateauTracker:                  # from_settings(settings); enter, observe, snapshot, close,
                                       # checkpoint, restore; exact distinct states, then HyperLogLog
def shape_from_gates(...); def symmetric_difference(before, after)
```

### 4.6 Campaign (`campaign/`)

```
campaign.toml ──resolve──► plan + Settings per worker ──freeze──► run directory
                                                                   │
            run/resume ──► coordinator (frozen source, owns campaign.lock)
                             │  spawns one `_worker` process per planned worker
                             │  every collect_seconds: read records.jsonl, re-verify, frontier, pool, status.json
                             │  every diversity_seconds: fleet_diversity of bests and chains
                             ▼
                           workers: Engine + RecordWriter (verify, save) + Pool + checkpoints
```

- **freeze.py**: `resolve(campaign)` → `Resolved(plan, settings, ...)` checks everything (targets,
  seeds, knobs, objectives, CPUs) and starts nothing; `freeze(resolved, out)` claims `out`
  exclusively and writes source copy + reproducible tarball, snapshots, settings with origins,
  environment and git state, with hashes in `freeze.json`; `verify_freeze` re-checks them.
- **coordinator.py**: `Collector` (records → verified frontier, `PoolBook`, diversity; testable
  without processes) and `Coordinator` (lock, sessions, worker processes, failure policy
  `stop | continue | restart`, staged shutdown on STOP / SIGINT / SIGTERM / SIGHUP / duration).
  Campaign time `t` continues across sessions from the largest `t` any process wrote.
- **worker.py**: `WorkerProcess` drives `engine.step()` itself, so checkpoints and status writes
  happen between whole proposals; `CoordinatorLink` stops it when its coordinator
  is gone; `DeadlineLink` serves `xorflux9 quick`.
- **records.py**: `RecordWriter` (verify → NCFF + verification sidecar → circuit JSON as commit
  marker → index line), `check_record` (independent re-verification), and `Backend`: every call
  the runtime makes into core, engine and telemetry, so a stub can replace them all.
- **checkpoint.py**: atomic JSON/bytes, torn-line-safe JSONL, process identity (pid + kernel start
  tick), `CampaignLock`, STOP requests, checkpoint envelopes bound to run, worker, plan, settings,
  source and matrix hashes.
- **cli.py**: `run`/`resume` exec the coordinator from the frozen copy, or with `--detach` start it
  in a new session with output in `coordinator.log`. The launcher reads the frozen campaign
  settings without a schema, so a run frozen by older or newer code still starts.

## 5. Code rules

- Python standard library only; tested on Python 3.12 only (v8: 3.11 and 3.12). The C++ kernel
  is optional and needs g++ and the CPython headers; nothing else. `unittest` tests in
  `xorflux9/tests`.
- Every module starts with a docstring saying what it does and how it fits the method. Every
  public class and function has a docstring. Comments explain why, not what.
- No tunable literal in algorithm or runtime code: declare a Knob.
- Hot loops: bind attributes to locals, plain for-loops, no `deepcopy`, no JSON, no I/O, no
  per-item exceptions, clock checks gated every 64–256 operations through `Budget`.
- The state is valid by construction; the independent verifier (`core.circuit.verify`) runs on
  every record before it is written and again in the coordinator, and the kernel's `check()`
  runs every `debug.check_every` proposals when enabled.
- Work units, not seconds, bound moves by default (`budget.mode = "work"`), so a proposal replays
  exactly from its seed. Wall-clock budgets are allowed and marked `deterministic=False`.
- Every move ships with a positive-control test: a small circuit where it must find a known
  one-gate improvement.
- Measure before optimising; keep the benchmark in `tests/bench_*.py` (not run by default).

## 6. Defaults chosen

`config explain KEY` gives each knob's evidence in its doc string. The ones
that shape the method:

| Knob | Default | Why |
|---|---|---|
| move weights (`moves.*.weight`) | walk.remove1 6, lns.rebuild 3, depth.repair 1, walk.expand 0.6, structural.translate 0.2, structural.cores 0.2; depth3.anneal 12 where it applies (real cap 3) | walk made nearly every record, LNS second; depth repair had the highest weighted yield per CPU-h in the 2026-10-28 campaigns; moves that never paid off were removed |
| `scheduler.mode`, `scheduler.cost` | `adaptive`, `seconds` | credit per second moves CPU to what pays off (52.7% of framework CPU went to engines that never improved) |
| `acceptance.*` | threshold: +1 uphill at p 0.15 within 2 of the chain best, neutral moves always kept | the v2 walk that made the records |
| `phase.burst_budget` | 400 proposals | 15 of 29 improvements came within 374 iterations of a fresh start |
| `objective.default_slack_gates`, `hard_cap_margin` | 1, 1 (soft depth slack for the gates objective, none right above the minimum depth) | slack then repair cut gates under caps; repair success falls fast with distance above the cap |
| `restart.stall_seconds`, `root_seconds` | 900 s, 3,600 s at 100 gates, scaled by size | the next-improvement rate after 15 min was 1/10 of the first minutes'; every 88 came within 3,855 s of its root |
| `restart.w_fresh / w_elite / w_shared / w_best` | 0.6 / 0.1 / 0.2 / 0.1 | fresh roots found new basins |
| `sharing.mode` | `pull` | forced adoption of better elites collapsed diversity |
| `worker.checkpoint_seconds`, `telemetry.epoch_seconds` | 60 s, 60 s | at most a minute of search lost on a crash; per-minute move statistics |
| `campaign.on_worker_failure` | `stop` (the `large` profile uses `restart`) | fail fast rather than run silently degraded |
| `restart.root_proposals`, `proposals_size_exponent`, `scheduler.half_life_proposals` | 0, null, 0 (v8: seconds timers) | the `v9` profile sets 1.5 M / 6.0 M-proposal timers, flat in size, and a 1.0 M-proposal half-life (section 6.1) |
| `restart.repair_loop` | 0 (v8: revert after every expired repair) | opt-in breaker of the repair-revert loop (section 2); not benchmarked |

### 6.1 Counted search timers and the `v9` profile

The knobs that shape the search and are measured in wall-clock seconds:
`restart.stall_seconds` (900), `restart.root_seconds` (3,600), `scheduler.half_life` (900 s of
chain time under `scheduler.cost = seconds`), `sharing.adopt_seconds` (opt-in, off),
`engine.proposal_seconds` (only with `budget.mode = time`) and the structural moves'
`max_seconds` / `constructor_seconds`. The cost unit itself (`scheduler.cost = seconds`) is
also wall clock. Operational intervals (checkpoints, epochs, status, coordinator collection)
stay in seconds; `campaign.collect_seconds` also paces pool updates, so sharing stays
timing-dependent in any case.

Counted equivalents (same semantics, replayable, default off so E0 holds):
`restart.stall_proposals` and `stall_work` (v8), `restart.root_proposals` (v9; not for a chain
holding the worker best, like `root_seconds`), `restart.proposals_size_exponent` (v9; the size
law of the counted timers, null = `size_exponent` as in v8), `scheduler.half_life_proposals`
(v9; the discount advances one step per proposal whatever it cost, the cost still prices the
moves), `sharing.adopt_proposals` (v9 prototype). `restart.limits(gates, incumbent)` reports
the effective limits.

**Conversion.** v8's proposals per second (epoch `its / dt`) came from two sources:
205 production worker logs of the 2026-10-29 .. 11-07 NIST batches (56 maps, 24-601 gates,
`circuits/*/logs/*/events.jsonl.gz`, 20 workers on 20 logical CPUs) and the 2026-12 bench9
baseline (12 scenarios, pinned CPUs;
`search/linear/bench9/results/baseline-v8-standard-part1.md` and `-part2.md`). v8's stall in
proposals is `900 s x rate x max(1, g/100)`. The script that computed the two tables and the
statistics below from those logs is not kept.

| bench9 scenario | gates (chain best, median) | v8 proposals/s | v8 stall (proposals) | v9 profile stall | v9 / v8 | v8 half-life (proposals) |
|---|---|---|---|---|---|---|
| sbox-bottom cap 4 | 29 | 6,622 | 5.96 M | 1.50 M | 0.25 | 5.96 M |
| joltik cap 5 | 44 | 2,854 | 2.57 M | 1.50 M | 0.58 | 2.57 M |
| mixcolumns cap 5 | 90 | 2,457 | 2.21 M | 1.50 M | 0.68 | 2.21 M |
| mixcolumns cap 4 | 91 | 2,942 | 2.65 M | 1.50 M | 0.57 | 2.65 M |
| mixcolumns cap 3 | 98 | 4,636 | 4.17 M | 1.50 M | 0.36 | 4.17 M |
| clefia-m1 cap 6 | 104 | 1,181 | 1.11 M | 1.50 M | 1.36 | 1.06 M |
| invmixcolumns cap 6 | 106 | 1,330 | 1.27 M | 1.50 M | 1.18 | 1.20 M |
| twofish cap 7 | 109 | 1,484 | 1.46 M | 1.50 M | 1.03 | 1.34 M |
| fox-mu4 cap 7 | 124 | 1,597 | 1.78 M | 1.50 M | 0.84 | 1.44 M |
| invmixcolumns cap 5 | 143 | 3,213 | 4.14 M | 1.50 M | 0.36 | 2.89 M |
| aria cap 8 | 384 | 749 | 2.59 M | 1.50 M | 0.58 | 0.67 M |
| fox-mu8 cap 10 | 538 | 471 | 2.28 M | 1.50 M | 0.66 | 0.42 M |

| production, by size | maps | v8 proposals/s (median) | v8 stall (median, range) | v9 / v8 (median) |
|---|---|---|---|---|
| 24-49 gates | 17 | 2,260 | 2.03 M (1.30-24.8 M) | 0.74 |
| 50-99 gates | 14 | 1,441 | 1.30 M (0.59-11.5 M) | 1.16 |
| 100-199 gates | 12 | 777 | 1.06 M (0.52-1.27 M) | 1.41 |
| 200-601 gates | 13 | 544 | 1.88 M (1.20-2.44 M) | 0.80 |

Rates fall with size (`rate ~ g^-0.73` production, `g^-0.80` bench; log residual sd 0.5), and
v8's size scaling of the seconds timers (exponent 1 above 100 gates) almost exactly undoes
that: least squares of `ln(stall)` on `ln(max(1, g/100))` per map gives an exponent of 0.005
(production, 56 maps; 0.11 without the two degenerate 4x4 maps at 11-25 M) and 0.018 (bench).
So a single proposals figure *with* the existing size law would not reproduce v8 (it would
multiply the stall by 5.4 at 538 gates and 6.0 at 601, where v8's own stall in proposals was
about what it was at 100 gates); the counted timers must be flat in size, hence
`proposals_size_exponent = 0`. The figure is the production median of v8's per-map stall,
1.48 M (geometric mean 1.46 M without the two outliers, inter-quartile range 1.20-2.14 M),
rounded to **1.5 M**; per map the profile's stall is within 0.5-2x of v8's on 48 of 56
production maps (range 0.06-2.9x; median ratio per size band 0.74-1.41). The bench runs v8 about 1.6x faster than production (uncontended
CPUs), where v8's 900 s meant 1.1-6.0 M proposals (median 2.4 M); the profile follows the
campaign conditions under which the evidence was measured (the improvement hazard after a new
best is negligible after ~1.7 M proposals; 0 of 292 plateaus of >= 600 s ended in an
improvement; both read from the same production logs, analysis not kept).
`root_proposals` = 4 x stall = **6.0 M** (v8's 3,600 / 900).
`half_life_proposals` = **1.0 M**: v8's half-life is not size-scaled, so in proposals it is
`900 x rate`, geometric mean 0.97 M over the production maps (median 1.13 M) but 0.20 M on
fox-mu8 and 3.1 M on 4x4 GF(16) maps; one figure cannot reproduce that 15x range, and a
size-dependent half-life would need the chain size inside the scheduler, so this is the
least-certain conversion of the profile. `incumbent_factor` (x2) is unitless and unchanged.

**Structural moves** keep wall-clock budgets by default (`max_seconds` 0.04 s,
`constructor_seconds` 0.03 s): their proposals are `deterministic = False` and they are off in
every replayable test. In v9 they have no native body and run through the bridge at Python
speed, so one call does what it did in v8; but under `scheduler.cost = seconds` their share of
*time* is what the priors and the bandit give them, so relative to native-speed walk/LNS
proposals they make fewer proposals per walk proposal than in v8 (native moves make 3.0-11.8
times as many proposals per CPU-second,
`search/linear/bench9/results/v8-vs-v9-standard-2026-12-12.md`; the same holds for any bridged
move, e.g. depth3.anneal). The vendored v2 kernels check the clock at about 15 places and split
the remaining time into fractional sub-budgets (`min(0.012, remaining x 0.2)`, `left x 0.7`,
`left x 0.35`); `moves.structural.*.budget = "work"` (opt-in, section 6.2) replaces every one
of those clock reads by a count of work ticks, with the same arithmetic.

### 6.2 Options added on 2026-12-12

All are opt-in: at the defaults below the engine behaves as before they were added
(`../bench9/perf_steps.py --check` holds the trajectory digests of 7 cases on both kernels). The
measurements are from 2026-12-12, from short runs (10-25 CPU-seconds, or 60 s of wall clock)
on the development host while it ran other jobs; their tables are not kept in the repository.
None of these options has been benchmarked on its own in long runs or campaigns, and none is
set by a shipped profile.

| Option | Default | What it does | Measured |
|---|---|---|---|
| `engine.skip_futile` | `false` | When the scheduler picks a move whose precondition says the proposal is a certain no-op at the chain's depth (`Move.futile_gate`; `depth.repair` when it has no goal or its goal is below the popcount bound), it draws again among the other moves; the no-op is not counted as a proposal, so proposal-counted timers do not advance on it. Test: `tests/test_v9_skip_futile.py`. | Paired runs of 12 CPU-s from fresh roots, `v9` profile: InvMixColumns cap 5, seeds 0-5, such no-ops were 9-52% of proposals with the option off, and the option on ended with fewer gates on all six seeds (by 2-22); Joltik cap 3, three seeds, no-ops 1-2% of proposals, one gate fewer twice and a tie. Not tested in long runs. |
| `engine.seed_repair_rounds` | 1 | When the repair of a seed that exceeds the search cap fails, it is called again from the shallowest state reached, up to this many calls, within `engine.seed_repair_work`. Test: `tests/test_v9_seed_repair_rounds.py`. | The repair alone, 8 RNG seeds, NIST's fox-mu8 540@14 to search cap 11: 1 call repaired 5 of 8, 4 calls 8 of 8 (0.7-21 s). InvMixColumns 96@8 to depth 5: 0 of 4 with 1 or 4 calls. No search benchmark. |
| `engine.charge_bookkeeping` | `true` (v8) | `false`: the cost credited to a move (`scheduler.cost = seconds`, recorder `cpu_s`) ends at the proposal's commit or undo and no longer includes the engine's work after a kept move (rebuild and polish of a record point, the archive offer, sampled-DAG records and their fsyncs). Test: `tests/test_v9_move_cost.py`. | 60 s `quick` runs, `v9` profile, default `true`: the cost charged to `walk.remove1` was 2.87 times its own on MixColumns cap 4 and 1.36 times on Joltik cap 5. The effect of `false` on results was not measured. |
| `engine.fresh_repair_clears_expiry` | `false` (v8) | A repair that ran out is acted on at the next periodic check; `true` makes a fresh repair opened in between clear that pending expiry instead of being reverted by it. Test: `tests/test_v9_repair_expiry.py`. | 2 of 557 `repair_expired` restarts in that day's logs reverted a fresh repair. Not benchmarked. |
| `worker.record_writes` | `"sync"` | `"background"`: one writer thread writes a record's files in order while the engine searches; improvements still wait for their files, sampled DAGs do not; checkpoints and stops drain the queue. A hard kill can lose queued sampled DAGs. Test: `tests/test_v9_record_writes.py`. | Runs of exactly 6,000 proposals in work mode on three maps gave the same trajectory digest in both modes. MixColumns cap 4, 60 s `quick`, 4 paired seeds: 19-38% more proposals with `"background"`. Not benchmarked for results. |
| `campaign.collect_on_change` | `false` (v8 timing) | The coordinator also collects as soon as a worker's `records.jsonl` grew (one `stat` per worker per `campaign.poll_seconds`), not only every `campaign.collect_seconds`. | Four paired 2-worker runs, MixColumns cap 4: median lag from a record to its frontier event 1.0-1.5 s off, 0.17-0.28 s on. The two uncontended "on" runs made 12% fewer proposals in total than their "off" pairs, almost all of it in one worker; whether the option causes that was not settled. Not benchmarked for results. |
| `scheduler.exhausted_proposals` (with `exhausted_families`, default `["lns", "structural"]`, and `exhausted_boost`, default 4.0) | 0 (off) | After this many proposals without a chain best, the plateau phase uses its priors with the cost shares of the named families multiplied by the boost; the bandit and the floor still apply. Test: `tests/test_engine_scheduler.py`. | 50,000, paired runs of 25 CPU-s on four maps against off: better 4, worse 1, tie 4 (sign test p = 0.375, not significant). |
| `scheduler.bridge_cost_divisor`, `scheduler.cost_divisors` | 1.0, `[]` (off) | Under `scheduler.cost = seconds`, a move without a native body on a native chain (or a named move) is priced at its seconds divided by this, so it gets more proposals. Pricing only. | Divisor 3, same runs: better 1, worse 2, tie 4; the structural moves' CPU share about doubled (InvMixColumns cap 5: 9.5% to 19%). |
| `scheduler.cost_prior_pulls` | null (= `prior_pulls`) | Pseudo pulls used for a move's mean cost alone. With the default 50 a slow move is priced near the fleet mean for its first 50-100 pulls. | Structural CPU share in the first 60 s epoch of `v9`-profile bench9 runs: 11.7-13.6%, against 4-8% later. Effect on results not measured. |
| `moves.walk.remove1.tries` | 1 | Victims tried within one `walk.remove1` proposal: after a victim without repair another is drawn, until a repair or free removal is found. The chosen edit has the same distribution as with 1. Native and Python bodies. Tests: `tests/test_native_walk.py`. | 4 against 1, runs of 10 CPU-s in work mode, 4-5 seeds per map: distinct chain states per CPU-second 1.60 times (MixColumns cap 4), 1.29 (fox-mu4), 1.71 (Joltik cap 5); mean best gates 96.00 and 96.25, 124.4 and 124.4, 44.2 and 44.0. |
| `moves.structural.translate.budget`, `moves.structural.cores.budget` (with `work_rate`, default 8.7e6) | `"seconds"` | `"work"`: every clock read of the vendored kernels becomes work ticks / `work_rate`, so `max_seconds` and `constructor_seconds` count work, the proposal replays from its seed and is `deterministic = True`. Test: `tests/test_moves_special_structural.py`. | `work_rate`: 121 structural calls logged in v8 `quick` runs on three maps, replayed with a CPU-time clock: 8.65e6 (translate) and 8.76e6 (cores) ticks per CPU-second. Seconds against work, 20 CPU-s, 5 seeds: MixColumns cap 4 mean best 93.6 and 93.8 gates; Joltik cap 5 44 gates in 9 of 10 runs. |
| `sharing.adopt_window_proposals` | 0 (adoption is permanent) | With adopt-on-improve on, an adopted chain gets this many proposals; if the worker best has not improved by then the worker returns to the chain the adoption replaced. Test: `tests/test_v9_adopt.py`. | Mechanism only (two 2-worker runs in which windows ended both ways). Not benchmarked for results. |
| `sharing.pool_keep` | `"first"` (v8) | `"sample"`: a full pool slot keeps the DAGs with the smallest hashes, a uniform sample of every distinct DAG recorded at the point, instead of the earliest ones. | Records of three 2-worker runs replayed into slots of 8: mean pairwise Jaccard distance of the kept DAGs 0.33-0.38 with `"first"`, 0.37-0.44 with `"sample"`. Effect on the search not measured. |

One default differs from v8 and affects telemetry only: `telemetry.followup_iterations` has a
fourth horizon, 100,000 proposals (v8: 100, 1,000, 10,000).

Changes of the same date that have no option and leave trajectories unchanged (same digests):
the split scan of `depth3.anneal` in C++ (`native/depth3_scan.cpp`), LNS rolls its bank back
when a rebuild reproduces the incumbent, faster Boyar-Peralta scoring in the constructor, a
memo of the own-depth polish on repair reverts, 5 instead of 7 fsyncs per record
(`tests/test_v9_record_fsync.py`), dossiers of `depth3.anneal` improvements replay, and
speed-ups of the vendored structural kernels.

## 7. Deviations from v8

v9 with every new option off follows v8's trajectory exactly (E0) *for runs that take no
checkpoint and import moves through the normal entry path*. Where v8 itself was not
reproducible, v9 deviates on purpose:

| | v8 | v9 | Why | Tested by |
|---|---|---|---|---|
| A1 checkpoint changes the search | `Engine.checkpoint()` called `Scheduler.state()`, which rescaled the discounted sums in place (other float rounding afterwards) and cleared the cached move probabilities (normally refreshed every `refresh_every` credits). A checkpointing engine followed another trajectory, and workers checkpoint every 60 s of wall clock, so even work-mode runs depended on timing. A resumed engine also lost the cache. | `state()` is pure: it writes v8's normalised sums plus `exact` (raw sums, scale, the cached cumulative lists per phase); `load_state` restores them exactly (missing `exact`, or a changed move list: v8's behaviour). | a checkpoint must not change the run; a resume must continue it | `test_v9_checkpoint_exact` neutrality (checkpoints at ~80 steps incl. both sides of periodic checks) and resume tests; negative controls with v8's `state()` fail them |
| A2 depth-3 resume | the annealer's partition was saved as `{str(parent): pairs}`; the campaign writer sorts keys, and `Partition.restore` rebuilds the parent order (`list(part.big)`, drawn from by re-pairs and the ILS descent) from that object's order | `pairing` is an ordered list `[[parent, pairs], ...]`; the object form still loads | the order is state | `test_resume_depth3_memory` (v8's encoding diverges at the first depth3 proposal after the resume), `test_depth3_pairing_order_survives_sorted_json` |
| A2 audit: pending repair expiry | `_repair_expired` (an expired repair waiting for the next periodic check, up to `periodic_every - 1` proposals) was not saved: a checkpoint in that window made the resumed chain skip the revert | saved as `chain.repair_expired` (only when set) | missing state | `test_resume_repair_expired_pending` (fails without it) |
| A2 audit: plateau drift phase | `PlateauTracker` did not save its drift-sampling counter | `since_drift` saved (telemetry only: `max_drift`) | exact telemetry after resume | final checkpoint digests in the resume tests |
| A3 move order | moves were scheduled in `REGISTRY` order, i.e. module import order: importing `moves.depth3` (which imports `moves.structural`) before `load_all()` put structural.translate, structural.cores, depth3.anneal first and changed the run from step 1 | `load_all()` returns `moves.base.CANONICAL_ORDER` (walk.remove1, walk.expand, lns.rebuild, depth.repair, structural.translate, structural.cores, depth3.anneal: the order of v8's normal entry path, checked by running v8 with `load_all()` first and after `config.registry.schema()`), unknown moves after it by name | determinism | `test_e0_default_move_order` (v9's own list vs v8's normal order, 1,500 steps identical), `test_load_all_ignores_import_order` |
| A4 lineage map | value set -> improvement id, cleared wholesale at 4,096 entries (every parent lost at once) and not checkpointed | keyed by `hash(frozenset(values))`, bounded at 4,096, oldest evicted first, checkpointed (`lineage`) | only telemetry reads it (restart `parent`, root and dossier lineage), never a decision: trajectory-neutral, so v8 and v9 trajectories are identical | E0 tests (unchanged trajectories), resume tests (equal checkpoint digests incl. root `parent`) |

Audit of the other checkpoint producers for the same class of defect (dict order after
sorted-key JSON, unsorted sets, floats, tuple/list): the engine (`chain` values sorted, RNG
state lists, `frontier` lists -> tuples, `best_seen` sorted int hashes used only for
membership, `moves` and `counters` keyed by name), acceptance (one int), phase (strings and
ints), archive (members as an ordered list of sorted value lists; nearest-neighbour distances
recomputed on load are the same minima), restart controller (ages and counts; `by_reason` /
`by_source` order only affects reports), plateau tracker (HLL registers; see above),
`walk.remove1` (`dead` sorted, membership only; `dead_on` an int hash), `lns.rebuild` (pool and
hot rings as ordered lists, `peel_seen` sorted hashes used for membership, `pending` lists ->
tuples), the native move bodies' `memory()` (same formats; sets are written sorted), the
foundation pin (`allowed` sorted -> frozenset), adopt-on-improve (`wait_s`, `next_it`), and the
recorder sidecar (id sequences, follow-up heap as lists -> tuples; telemetry only). Floats
(scheduler sums, ages) round-trip exactly through Python's JSON. Found nothing else.
Not checkpointed and harmless: the frontier-dominance cache (`_dominated`, recomputed),
`_useful` pairs (derived), the bridge's Python mirrors (rebuilt from values; states are a
function of (U, cap)).

Invariants after A1-A4 (`tests/test_v9_checkpoint_exact.py`, Python and native backends and
across them, replayable settings): (1) checkpoint neutrality: identical `StepResult` streams,
records and final checkpoint digests with and without checkpoints; (2) resume exactness: a
checkpoint after step K, written and read by `campaign.checkpoint.save_checkpoint` /
`load_checkpoint` (sorted keys) and resumed with `Engine.resume`, continues identically, with
K inside a repair phase, between a repair's expiry and its periodic check, after restarts,
with the depth-3 annealer holding a partition (real cap 3) and inside a foundation pin; (3)
E0 for runs without checkpoints (`tests/test_v9_e0.py`, whose final checkpoint comparison maps
v9's format to v8's: `scheduler.exact`, `lineage`, `chain.repair_expired` and the ordered
depth3 `pairing`).

## 8. Known limitations

- **Structural moves are Python only.** `structural.translate` and `structural.cores` have no
  native body; on a native chain they run through the bridge. In the 2026-12-12 comparison a
  structural proposal on fox-mu8 cap 10 cost 231-308 ms in v9 against 66-76 ms in v8
  (`../bench9/results/v8-vs-v9-standard-2026-12-12.md`, search profile of `fox8-cap10-nist`).
  `depth3.anneal` and the root constructors are Python too; only the annealer's split scan is
  native.
- **Native `restore()` after an outer commit.** Restoring an `Undo` whose journal was already
  closed raises ValueError on the native kernel; the Python kernel re-applies it. No code in
  the package takes that path (native/README.md lists this and the other known differences).
- **The Python-against-native equivalence matrix was last run on an earlier snapshot.** No
  output of `../bench9/traj.py matrix` for the two kernels is kept, and the kept v8-against-v9
  matrix (`../bench9/results/equivalence-E0-v8-vs-v9py-snapshot-f318fd2f.txt`) is from a
  snapshot taken on 2026-12-12, before the changes of section 6.2. What runs on the current
  code is the unit tests (`tests/test_v9_e0.py`, `tests/test_native_engine.py`,
  `tests/test_v9_checkpoint_exact.py`) and the digests of `../bench9/perf_steps.py --check`.
- **No campaign-mode comparison of v8 and v9.** The kept benchmark compares single workers on
  12 cases; of its one 6-worker campaign case only the v8 side was run. In that benchmark v8's
  own proposals per CPU-second were 0.48-0.66 of its rates in the baseline run of the same
  cases (`baseline-v8-standard-part1.md`, `-part2.md`); the ratio of 3.0-11.8 is between
  engines interleaved within the one run.
- **The options of section 6.2 and `restart.repair_loop` have not been benchmarked on their
  own.** The `v9` profile's figures are conversions of v8's timers (section 6.1), not tuned
  values; the profile was run only as the `v9p` engine of the kept single-worker benchmark.
- **Python 3.12 only.** v9 was tested on CPython 3.12. The C++ code reproduces CPython 3.12's
  `random.Random` stream and relies on its hashes; other versions have not been tried.
- **Targets with a `timing` entry and maps of more than 256 inputs** use the Python kernel
  (`core/timed.py` has no native port).
- **Not run in CI:** the ASan/UBSan fuzzer (`native/tests/run_fuzz.py`) and the Lean
  certificates (`../lean/`).
