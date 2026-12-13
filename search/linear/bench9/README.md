# bench9: benchmarks and trajectory checks for XORFlux v8 and v9

Scripts that compare v8 ([../xorflux/](../xorflux/)) with v9 ([../xorflux9/](../xorflux9/)),
the specs they read and the results that the v9 documents cite. Standard library only. Run
every command from the repository root; each script's docstring is its reference.

## Scripts

| Script | Does |
|---|---|
| `bench.py` | benchmark harness. `run SPEC --out DIR` runs every (case, engine, repetition): one pinned single-worker `quick` process per run, or a campaign with its coordinator; `report DIR` writes `report.md` and `report.json` (final bests, CPU time to thresholds, paired and rank-sum tests, proposals per CPU-second, move mix). Every counted result is re-verified by `circuits/check.py`. Also `collect`, `snapshot` (freeze a copy of a package to benchmark while the tree changes) and `power` (repetitions needed for an effect size). |
| `traj.py` | trajectory recorder and differ. `record` drives an engine step by step in deterministic settings (`scheduler.cost = work`, `budget.mode = work`, wall-clock restart timers off) and writes every `StepResult` with state and RNG digests; `diff` reports the first divergence of two recordings; `matrix` runs a spec for two engine configurations and prints identical or diverged-at per job. |
| `perf_steps.py` | steps per CPU-second of `Engine.step` on v9's two kernels over 7 deterministic cases, each with a recorded trajectory digest. `--check` fails if a digest differs from the recorded one, so a change that alters behaviour is noticed. |
| `analyze.py` | behaviour summary of one or more run directories of either version, from their telemetry: timeline, improvements with lineage, moves, restarts, plateaus, repair phases, sharing, throughput, anomaly flags. Read-only. |

```bash
python3 search/linear/bench9/perf_steps.py --check                                   # digests on both kernels
python3 search/linear/bench9/bench.py run search/linear/bench9/specs/smoke.toml --out /tmp/bench9/smoke
python3 search/linear/bench9/bench.py report /tmp/bench9/smoke
python3 search/linear/bench9/traj.py matrix search/linear/bench9/specs/equivalence.toml \
    --a "pkg=xorflux,label=v8" --b "pkg=xorflux9,set=engine.backend=python,label=v9py"
```

The specs pin runs to CPUs 12–17 (`cpus` in `[bench]`); change it for a smaller machine.

## Specs

| Spec | What |
|---|---|
| `specs/smoke.toml` | 2 maps, 30 s per run, 2 repetitions: checks that the harness works; too small to show a difference |
| `specs/standard.toml` | 12 single-worker cases on 9 maps (budgets 120–600 s, 5–6 repetitions) and one 6-worker campaign case |
| `specs/long.toml` | budgets of 1–2 hours per run, 6 repetitions; no result of it is kept |
| `specs/equivalence.toml` | the jobs of `traj.py matrix`: maps, caps, starts, seeds and variants (restarts, checkpoint, resume, structural moves) |

## Kept results

Paths inside the files were replaced: `<tmp>` stands for the temporary directory of the run.

| File | What |
|---|---|
| `results/v8-vs-v9-standard-2026-12-12.md` | report of the comparison run of 2026-12-12 (its title names the spec as it was called then, `early.toml`): v8, v9 (`engine.backend=native`) and `v9p` (v9 with the counted timers of the `v9` profile) on the 12 single-worker cases of the standard spec, 5–6 runs per engine and case. Of the 6-worker campaign case only the v8 side was run. |
| `results/v8-vs-v9-standard-2026-12-12.toml` | the spec of that run; its v9 engines point at a frozen copy of the package (`bench.py snapshot`) that is not kept |
| `results/baseline-v8-standard-part1.md`, `.json`; `-part2.md`, `.json` | v8 alone on the same 12 cases (two runs of the standard spec, 5 and 7 cases), 2026-12; the source of the v8 proposal rates in [../xorflux9/DESIGN.md](../xorflux9/DESIGN.md) section 6.1 |
| `results/equivalence-E0-v8-vs-v9py-snapshot-f318fd2f.txt` | `traj.py matrix` of v8 against v9 on its Python kernel, from a snapshot of v9 taken on 2026-12-12 (f318fd2f is the digest of its sources); not re-run since |
| `results/equivalence-v8-hashseed1-vs-2.txt` | the same matrix for v8 against itself under `PYTHONHASHSEED` 1 and 2 |

**Proposals per CPU-second.** In the comparison run v9 made 3.0–11.8 times as many proposals
per CPU-second as v8 (per-case medians, v9 against v8, same run, engines interleaved on the
same CPUs). v8's own rates in that run were 0.48–0.66 of its rates in the baseline run of the
same cases; against the baseline rates the ratio would be 1.7–6.6. The cause of the difference
between the two v8 runs was not examined.

**Reading the equivalence files.** The first table compares the two configurations job by job;
all its lines say `identical` except the `structural` variant, whose moves run under wall-clock
budgets and are expected to diverge. The second table compares runs within one
configuration. Its `DIVERGED` lines for `ckpt` and `resume` against `default` are v8's
behaviour that taking a checkpoint changes the scheduler's state (digest `K`) and, in some
jobs, the trajectory after it; a resumed run against the run that only took the checkpoint is
identical in 58 of 62 jobs. Both appear equally under `v8` and `v9py` because the snapshot was
taken before v9's changes A1 and A2 ([../xorflux9/DESIGN.md](../xorflux9/DESIGN.md) section 7).

Not kept: the run directories, and any campaign-mode result for v9.
