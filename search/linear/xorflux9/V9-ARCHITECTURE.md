# XORFlux v9: architecture and equivalence contract

v9 is v8's search with the value-set kernel, the proposal bodies of four moves and the depth-3
scan also written in C++. It lives in `search/linear/xorflux9/` beside v8
(`search/linear/xorflux/`), which stays unchanged as the reference. v9 began on 2026-12-12 as a
byte copy of v8 with the package renamed. Without the C++ extension the Python kernel runs and
gives the same trajectories (section 2). The module contract is [DESIGN.md](DESIGN.md); the
build and the C++ interfaces are in [native/README.md](native/README.md).

## 1. What is in which language

v8 is pure Python. In cProfile runs of 25 s `quick` searches (aes-mixcolumns cap 4, fox-mu8
cap 10, joltik cap 5; 2026-12-12, profiles not kept) nearly all of the time was inside
`core/valueset.py` and the move modules, and little in the engine loop (`Engine.step`:
scheduler, acceptance, phases, telemetry). The chain state is a pure function of (U, cap) with
canonical witnesses, and every random choice is made over sorted data, so another
implementation of the kernel can follow exactly the same trajectory, and that can be tested.
v9 therefore keeps v8's search logic and replaces the code that executes it.

| Layer | Language | Notes |
|---|---|---|
| Campaigns, coordinator, configuration, telemetry, dossiers, records, restart / phase / scheduler / acceptance logic, constructors | Python (v8's code, changed only where sections 4 and DESIGN.md section 7 say) | |
| Value-set kernel; proposal bodies of `walk.remove1`, `walk.expand`, `lns.rebuild`, `depth.repair`; the split scan of `depth3.anneal` | C++17, one CPython extension per mask width (64, 128, 256 bits), built with g++, no third-party dependency | measured against v8: 3.0–11.8 times as many proposals per CPU-second (medians of 12 single-worker cases, 2026-12-12, [bench9/results/v8-vs-v9-standard-2026-12-12.md](../bench9/results/v8-vs-v9-standard-2026-12-12.md)) |
| `structural.translate`, `structural.cores`, the rest of `depth3.anneal`, the root constructors | Python only | on a native chain they run through the bridge (section 3) at Python speed |
| Certificates of result circuits | Lean 4 (core only, no Mathlib), [../lean/](../lean/README.md) | a kernel-checked proof that a circuit computes its matrix; not run in CI |

The C++ code is tested by the differential tests against the Python kernel
(`tests/test_native_*.py`, run in CI) and by a self-checking fuzzer built with ASan and UBSan
(`native/tests/run_fuzz.py`, not run in CI).

## 2. Equivalence contract

* **E0 (Python kernel = v8).** `xorflux9` with `engine.backend = "python"` and every v9 option
  at its default produces the same trajectory as v8 for the same seed and settings, for runs
  that take no checkpoint (DESIGN.md section 7 lists where v9 deviates on purpose). Test:
  `tests/test_v9_e0.py`.
* **E1 (kernel).** For any sequence of kernel operations, every observable of the native state
  (return values, levels, witness parents, kids, triple partners, stuck sets, `values()`,
  `key()`, `gates()`, repair enumerations, `extract`, `peel`, `strands`, `unlocks`) equals the
  Python `ValueSet`'s. Where Python returns a set, the native kernel returns the same set.
  Test: `tests/test_native_kernel.py`. The known differences, none of them reachable from the
  engine, are listed in native/README.md.
* **E2 (moves).** Given the same state (U, cap), move memory, knobs, budget and proposal seed,
  a native move returns the same trace (keys, values, key order), the same work count and
  leaves the same state as the Python move. Tests: `tests/test_native_walk.py`,
  `tests/test_native_lns_depth.py`.
* **E3 (engine).** With `scheduler.cost = "work"` and `budget.mode = "work"` a native-kernel
  engine produces the same `StepResult` stream, state keys, records and dossiers (timing
  fields aside) as the Python kernel, including across checkpoint/resume and restarts. Tests:
  `tests/test_native_engine.py`, `tests/test_v9_checkpoint_exact.py`; the digests of
  `../bench9/perf_steps.py --check` must be equal on both kernels.

In the default configuration (`scheduler.cost = "seconds"`) trajectories are not reproducible
in either version, so E0–E3 say nothing about it directly; the comparison there is the
benchmark of section 5.

Floating point: the build uses `-ffp-contract=off` and not `-ffast-math`, and the C++ keeps
Python's expression order. RNG: `native/pyrandom.hpp` reproduces CPython's `random.Random`
bit for bit (MT19937, `seed(int)`, `random`, `getrandbits`, `_randbelow`, `randrange`,
`randint`, `choice`, `shuffle`, `sample`). The C++ follows CPython 3.12's RNG stream and
hashes; v9 has been tested on Python 3.12 only.

## 3. Layout

```
xorflux9/
  native/
    mask.hpp          Mask: XF_WORDS 64-bit words (the module is built for 1, 2 and 4 words)
    pyrandom.hpp      CPython-exact random.Random
    kernel.hpp/.cpp   native ValueSet (E1)
    moves_walk.cpp, moves_lns.cpp, rebuild.cpp, moves_depth.cpp   native move bodies (E2)
    depth3_scan.cpp   the split scan of moves/depth3.py
    module.cpp        CPython binding: _xfnative_w1 / _w2 / _w4
    build.py          g++ build, no dependencies; --sanitize for ASan/UBSan builds
    tests/            C++-level tests and the fuzzer
  core/native_state.py   NativeValueSet (Python face of the native state), the loader and the
                         bridge that runs a Python move on a native chain
  ...                 v8's modules (DESIGN.md section 3)
../lean/XorCert/      Lean 4 package: circuit semantics, checker, soundness proof, certificates
../bench9/            trajectory recorder and differ, v8-v9 benchmark harness, results
```

`engine.backend`: `auto` (native when the extension loads, the target has no `timing` entry and
n <= 256; else python), `native`, `python`. The environment variable `XORFLUX9_BACKEND`
overrides `auto`.

Bridge: for a move without a native body the engine builds a Python `ValueSet` from the native
state's sorted values, runs the Python move on it, and applies the journal's net
(added, removed) to the native state inside a native journal. Because the state is a pure
function of (U, cap), the result is the same as on the Python kernel; the move itself runs at
Python speed.

## 4. Search changes relative to v8 (all opt-in, default off)

* Foundation restarts (`restart.w_foundation`, ported from branch phase-2026-11-09).
* Adopt-on-improve, archive sampling past the record cap and the group watcher (the v9
  prototype of 2026-10-31).
* Counted search timers (`restart.root_proposals`, `restart.proposals_size_exponent`,
  `scheduler.half_life_proposals`) and the `v9` profile that switches to them
  (DESIGN.md section 6.1).
* Repair-loop breaker (`restart.repair_loop`, DESIGN.md section 2).
* The options added on 2026-12-12 (DESIGN.md section 6.2).

With all of them off, E0 holds.

Deliberate deviations from v8 where v8 was not reproducible (DESIGN.md section 7): a
checkpoint no longer changes the running engine (A1), a resume continues exactly (A1, A2 and
the pending repair expiry), the move order no longer depends on import order (A3), the lineage
map is bounded oldest-first and checkpointed (A4). E0 therefore holds for runs that take no
checkpoint (every v8 run that took one was timing-dependent);
`tests/test_v9_checkpoint_exact.py` checks the new invariants.

## 5. Benchmarks and checks that exist

All in [../bench9/](../bench9/README.md):

* **v8 against v9, single worker** (`bench.py`, 2026-12-12,
  `results/v8-vs-v9-standard-2026-12-12.md`): 12 `quick` cases on 9 maps, budgets of 120–600 s,
  5–6 runs per engine, pinned CPUs, production settings, three engines (v8, v9, v9 with the
  counted timers of the `v9` profile). Every final best is a record re-verified by
  `circuits/check.py`. The file gives, per case, the final bests, CPU time to thresholds,
  rank-sum tests, proposals per CPU-second and the move mix.
* **v8 baseline** (`results/baseline-v8-standard-part1.md`, `-part2.md`): the same 12 cases with
  v8 alone, the source of the v8 rates in DESIGN.md section 6.1.
* **Trajectory equivalence** (`traj.py matrix`, `results/equivalence-*.txt`): v8 against v9 on
  the Python kernel (E0), and v8 against itself under two `PYTHONHASHSEED` values.
* **Step rate and trajectory digests** (`perf_steps.py --check`): 7 deterministic cases whose
  digests must be equal on both kernels and equal to the recorded values.

Not done: a campaign-mode (several workers, sharing on) comparison of v8 and v9 (the benchmark
file has the v8 side of one 6-worker case only), and benchmarks of the individual opt-in
options (DESIGN.md section 6.2 says which measurements exist for each). Other limitations are
listed in DESIGN.md section 8.
