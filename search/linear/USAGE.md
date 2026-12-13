# Using XORFlux (v8)

How to run XORFlux v8, configure it, add a map and read its output. How it works is in
[HOW-IT-WORKS.md](HOW-IT-WORKS.md).

It needs Python 3.11 or newer and nothing outside the standard library. **Run every command
from the repository root.** (`python3 -m xorflux ...` from inside `search/linear/` also works.)

## Quick start

```bash
python3 search/linear/xorflux map list                                # the maps in circuits/
python3 search/linear/xorflux quick aes-mixcolumns --seconds 60       # one worker, in this terminal
python3 search/linear/xorflux quick joltik --seconds 60 --depth-cap 5

python3 search/linear/xorflux run search/linear/campaigns/joltik.toml --out search/linear/runs/joltik --detach
python3 search/linear/xorflux status search/linear/runs/joltik

python3 -m unittest discover -s search/linear/xorflux/tests -t search/linear # tests, about 2 minutes
```

A map is named after its folder in `circuits/` (`aes-mixcolumns`, `aria`, `twofish`, `grostl`,
`clefia-m1`, ...; `map list` shows all 61); a path to any `.mat.txt` file works too. Every
command has `--help`.

## Commands

| Command | Does |
|---|---|
| `plan FILE.toml` | resolve and check everything (maps, seeds, knobs, CPUs) and print the plan; starts nothing |
| `run FILE.toml --out DIR [--seconds 2h] [--detach]` | freeze source, settings, map and seeds into `DIR`, then start the coordinator from that frozen copy |
| `status DIR` | frontier, pool, diversity, one row per worker |
| `stop DIR [--wait 120]` | workers checkpoint and exit |
| `resume DIR [--seconds N] [--detach]` | continue from the checkpoints (campaign time carries on) |
| `verify DIR` | check the frozen files and re-verify every record independently |
| `report DIR` | CSV tables and a self-contained `DIR/report/report.html` |
| `quick MAP [--seconds N] [--depth-cap D] [--seed S]` | one worker in this process, no coordinator; writes `search/linear/runs/quick-MAP-TIME/` |
| `map list`, `map show NAME`, `map new NAME ...` | the maps in `circuits/`; add one ([below](#adding-a-map)) |
| `config explain [SECTION]`, `config show` | the knobs ([below](#configuration)) |

Use `--detach` for any run you do not watch. Without it, the coordinator lives in your
terminal and stops when the terminal closes (Ctrl-C stops it cleanly). `--seconds` takes
`3600`, `90m` or `2h30m`, and `0` means until stopped. A frozen run keeps running the code it
was frozen with, so editing `search/linear/xorflux/` during a campaign is safe.

## Campaigns

`search/linear/campaigns/<map>.toml` holds a campaign with the settings that were run for that map
(1 hour, 20 workers in groups by depth cap; 2026-10-29, and 2026-10-30 for ARIA, Twofish,
Grøstl and CLEFIA M1). Seed paths in them are relative to the file, and the seed circuits
are in `search/linear/seeds/<map>/` (NIST's circuits are named `nist-g<G>-d<D>.json`). A plan with
more workers than free CPUs is refused. Add `--set campaign.allow_oversubscription=true` to
run it anyway, or lower `count`.

A campaign file:

```toml
[campaign]
name = "my-run"
seed = 1
duration = "2h"
sharing = "pull"

[set]
"restart.stall_seconds" = 1200.0

[[workers]]
name = "cap7"
target = "fox-mu4"              # a map name or a .mat.txt path
count = 4
depth_cap = 7                   # or "none"; a list cycles over the group's workers
seeds = ["target"]              # "target" (search/linear/seeds/<map>/), "root", or a circuit JSON path
[workers.set]
"objective.soft_depth_slack" = 3
```

Campaign files that show more features are in [xorflux/examples/](xorflux/examples/).

## Configuration

Every tunable value is a *knob*. Each knob is declared next to the code that reads it, with
its type, legal values and a doc string. You never need to edit code to change one:

```bash
python3 search/linear/xorflux config explain                  # every knob section
python3 search/linear/xorflux config explain restart          # the knobs of one section
python3 search/linear/xorflux config show > mine.toml         # every knob as an editable profile
python3 search/linear/xorflux plan search/linear/campaigns/fox-mu4.toml --settings   # what each worker will get
```

Values stack from the lowest to the highest priority, and each value remembers which layer
set it:

| Where | Scope |
|---|---|
| `search/linear/xorflux/config/profiles/*.toml` (`default`, `quick`, `large`, `depth`) or your own profile file | every campaign that lists the profile in `profiles = [...]` |
| `[set]` in a campaign file | the campaign |
| `objective` / `depth_cap` / `gate_limit` and `[workers.set]` in a `[[workers]]` group | one group |
| `per_worker = [{...}, ...]` | single workers (the list cycles) |
| `--set key=value` on `run`, `plan`, `quick`, `config show` | one run |

TOML has no null, so write `"none"` (`--set objective.depth_cap=none`). The knobs that matter
most:

| Knob | What it does |
|---|---|
| `objective.depth_cap`, `objective.soft_depth_slack` | the real cap records must meet, and the extra depth allowed while searching |
| `moves.<family>.<move>.weight` | prior share of each move (`config explain moves`) |
| `restart.stall_seconds`, `restart.root_seconds` | when a stalled chain restarts, and how long one root may be followed |
| `restart.w_fresh`, `w_elite`, `w_shared`, `w_best` | where a restart starts from |
| `sharing.mode` | `pull` (take pool elites at restarts) or `off` |
| `phase.burst_budget`, `phase.repair_budget` | length of the burst and repair phases |
| `engine.record_polish_nodes` | node limit of the own-depth polish of new points (0 turns it off) |
| `scheduler.reference` | (gates, depth) points used to weigh improvements by how close they are to them (the campaigns set their goal points) |

## Adding a map

```bash
python3 search/linear/xorflux map new twofish-mds --gf 0x169 --bytes "01 ef 5b 5b; 5b ef ef 01; ef 5b 01 ef; ef 01 ef 5b"
python3 search/linear/xorflux map new groestl-p --gf 0x11b --circulant "02 02 03 04 05 03 05 07"
python3 search/linear/xorflux map new my-map --rows my-matrix.txt          # 0/1 rows, NIST or plain
python3 search/linear/xorflux map show twofish-mds
python3 search/linear/xorflux quick twofish-mds --seconds 300
```

`map new` writes `circuits/NAME/NAME.mat.txt` (use `--circuits DIR` to try a map somewhere
else first). An element matrix over GF(2^m) is given in hex with its field modulus. `m` is the
degree of the modulus, and bits follow the AES convention: input `x_(m*b+r)` is bit `r` (least
significant first) of input element `b`, and the same for outputs. A map file uses NIST's
matrix format, with one extension for affine maps: an optional extra line of one 0/1 constant
per output row (`y_i = row_i·x ⊕ c_i`; the search works on the linear part).

A target JSON (a path in place of a map name) may carry
`"timing": {"arrival": [...], "deadline": [...]}`: input `i` is then available at level
`arrival[i]` and row `r` must be computed by level `deadline[r]`, in the search and in the polish
(`core/timed.py`). It is for the XOR part of a circuit with fixed AND gates, where AND outputs
arrive late and AND inputs are due early.

For a campaign, copy a file from `search/linear/campaigns/` and change `target`. To start from known
circuits, put their JSON files in `search/linear/seeds/NAME/` (`seeds = ["target"]`) or list their
paths. `python3 circuits/add.py RUN_DIR/workers/WORKER/records/gG-dD-HASH.json` adds a
recorded circuit to `circuits/` with its logs, and checks it.

## Output

```
DIR/
  plan.json, settings/, targets/, seeds/, source/   what was frozen (the run is reproducible from these)
  status.json, campaign.jsonl                       coordinator summary and events (frontier, pool, diversity)
  pool/<map>.json                                   distinct verified circuits per (gates, depth) point
  report/                                           `report` output
  workers/<id>/
    records/g<G>-d<D>-<dag>.json                    a recorded circuit (+ .ncff, + .verification.json)
    records.jsonl                                   index of the worker's records
    dossiers/<id>.json                              one per improvement: move trace, state before/after, replay seed
    events.jsonl                                    the worker's events (epochs, improvements, plateaus, restarts)
    status.json, checkpoint.json, error.json        live state, resumable engine state, failure (if any)
```

A record is one distinct circuit at a nondominated (gates, depth) point. It is written only
after it verifies. Each `frontier` event in `campaign.jsonl` names the record, the worker
that found it and the dossier that explains it:

```bash
jq -r 'select(.ev=="frontier") | "\(.t|floor)s \(.point.gates)@\(.point.depth) \(.by) \(.move)"' DIR/campaign.jsonl
```

All fields are listed in [xorflux/telemetry/schema.md](xorflux/telemetry/schema.md).

## v9 (xorflux9)

v9 is in [xorflux9/](xorflux9/) beside v8 and takes the same commands, campaign files and
knobs; replace `xorflux` by `xorflux9` in the commands above. It has been tested on Python
3.12 only. What differs:

```bash
python3 search/linear/xorflux9/native/build.py                        # build the C++ kernel with g++ (optional)
python3 search/linear/xorflux9 quick aes-mixcolumns --seconds 60      # uses the C++ kernel when it is built
python3 search/linear/xorflux9 quick aes-mixcolumns --seconds 60 --set engine.backend=python
python3 search/linear/xorflux9 quick aes-mixcolumns --seconds 60 --profile v9

python3 -m unittest discover -s search/linear/xorflux9/tests -t search/linear                           # tests on the C++ kernel, about 4 minutes on 4 CPUs
XORFLUX9_BACKEND=python python3 -m unittest discover -s search/linear/xorflux9/tests -t search/linear   # the same tests on the Python kernel
```

- **The kernel.** `engine.backend` is `auto` (the default: the C++ kernel when its module
  loads, the map has at most 256 inputs and the target has no `timing` entry; otherwise the
  Python kernel), `native` (an error if the module cannot load) or `python`. The environment
  variable `XORFLUX9_BACKEND` overrides `auto`. The C++ kernel needs g++ and the CPython
  headers and nothing else. `xorflux9/native/build.py` builds it and exits with status 1 if that
  fails; when the module is missing or older than its sources, the first run builds it. With
  the same seed and deterministic settings the two kernels give the same trajectory; the
  C++ kernel made 3.0–11.8 times as many proposals per CPU-second as v8 in single-worker runs
  on 12 cases
  ([bench9/results/v8-vs-v9-standard-2026-12-12.md](bench9/results/v8-vs-v9-standard-2026-12-12.md)).
- **The `v9` profile** (`--profile v9`, or `profiles = ["default", "v9"]` in a campaign file)
  counts the restart timers and the scheduler's half-life in proposals instead of seconds,
  with figures converted from v8's timers at v8's speed
  ([xorflux9/DESIGN.md](xorflux9/DESIGN.md) section 6.1). Without it v9 keeps v8's
  timers in seconds, which hold more proposals on the faster kernel.
- **Options v9 adds** are all off by default; `config explain` documents each, and
  [xorflux9/DESIGN.md](xorflux9/DESIGN.md) section 6.2 says what was measured for each.
- **Searches seeded from an already small circuit at its depth cap, on large maps:** consider
  `objective.soft_depth_slack = 0` (`--set objective.soft_depth_slack=0`, or in a group's
  `[workers.set]`). On 2026-12-13, Khazad workers at depth cap 9 seeded from a 376-gate
  circuit spent 99.9% of their proposals at depth 10 with the default slack of 1 and found
  nothing in 8 h; with slack 0 they reached 359 gates in 15 min.

The developer reference is [xorflux9/DESIGN.md](xorflux9/DESIGN.md), with the known
limitations in its section 8.
