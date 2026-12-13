# XORFlux

**XORFlux: Adaptive Search for Size- and Depth-Efficient XOR Circuits.** It looks for XOR
circuits with few gates, then low depth, for any GF(2) linear map. It needs Python 3.11 or
newer and nothing outside the standard library.

The current version is v8, in [`xorflux/`](xorflux/). The search is still being developed, so
v8 is not the last version. Up to v8 it was called `xorsearch`, the name the logs of its runs
still use.

v9, in [`xorflux9/`](xorflux9/), is v8's search with the value-set kernel, the walk,
LNS-rebuild and depth-repair move bodies and the depth-3 scan also in C++. The C++ part is
optional and is built with g++; without it v9's Python kernel runs and gives the same
trajectories. v9 found the circuits added on 2026-12-12 and 2026-12-13 and lives beside v8,
which stays in `xorflux/` unchanged as the reference. v9 has been tested on Python 3.12 only.

| Page | What is in it |
|---|---|
| [HOW-IT-WORKS.md](HOW-IT-WORKS.md) | the method of v8: workers, moves, campaigns, the soft depth cap, the polish |
| [USAGE.md](USAGE.md) | how to run v8: commands, campaigns, configuration, adding a map, output |
| [HISTORY.md](HISTORY.md) | how we got to v8: every version, the failed experiments and the decisions they led to |
| [xorflux/DESIGN.md](xorflux/DESIGN.md) | developer reference: interfaces, invariants, the evidence behind the defaults |
| [xorflux/telemetry/schema.md](xorflux/telemetry/schema.md) | event, record and dossier formats |
| [xorflux9/DESIGN.md](xorflux9/DESIGN.md) | v9 developer reference: the same contract, the options v9 adds, its deviations from v8, known limitations |
| [xorflux9/V9-ARCHITECTURE.md](xorflux9/V9-ARCHITECTURE.md) | v9: what is in C++, the equivalence contract with v8, the benchmarks that exist |
| [xorflux9/native/README.md](xorflux9/native/README.md) | v9's C++ kernel: files, build, interfaces, tests |
| [bench9/README.md](bench9/README.md) | the v8-against-v9 benchmark and trajectory tools, and their kept results |
| [lean/README.md](lean/README.md) | Lean 4 certificates that a circuit computes its matrix with its gate count and depth |

```bash
python3 search/linear/xorflux map list                                # the maps in circuits/
python3 search/linear/xorflux quick aes-mixcolumns --seconds 60       # one worker, in this terminal
```

Run every command from the repository root.

| Folder | Content |
|---|---|
| [xorflux/](xorflux/) | the current version's code (v8) |
| [xorflux9/](xorflux9/) | v9's code: v8's search, with a C++ kernel beside the Python one |
| [bench9/](bench9/) | benchmark harness, trajectory recorder and differ for v8 and v9, kept results |
| [lean/](lean/) | Lean 4 package and scripts that certify circuits; not run in CI |
| [campaigns/](campaigns/) | one campaign file per map, as run |
| [seeds/](seeds/) | known circuits campaigns start from (NIST's, per map) |
| [versions/](versions/) | older versions' code, as they ran |
