# Verification

## What `lean/verify.sh` does

1. `sha256sum --quiet -c SHA256SUMS`: every shipped file matches its hash.
2. `lake build`: builds the default target `Endpoint76`, which imports the whole development
   (about 1,750 Lake jobs, 1,703 top-level modules). Each module that ends with `#print axioms`
   prints the axioms of its main theorems as it is built.
3. Four Lean audits with `--tstack=65536`: `checks/Check.lean` (275 theorem roots, all their
   37,997 reachable declarations, allowed axioms only, no `sorryAx`), `checks/Use.lean`,
   `checks/Control.lean`, `checks/KeyExamples.lean`.
4. About twenty Python recomputations (`checks/*.py`) of finite facts, each compared byte for byte
   (`cmp`) with the JSON shipped in `checks/`, including two independent enumerations that must
   agree on 1,180 forests.
5. Prints `Lean audit and independent checks passed.`

The Python checks supply no premise to the Lean proof; they cross-check the finite data the Lean
files also decide. The expected last lines are in [README.md](README.md#check).

## Requirements and cost

Lean 4.24.0 (`elan` installs it from `lean/lean-toolchain`), Lake, a C compiler, Python 3.10+,
GNU `sha256sum`. No network access after the toolchain is installed; no Lean packages are fetched.
Building needs several gigabytes of disk for `.lake/`. Memory: 14 GB were reserved for the runs
below; 8 GB is probably not enough for the parallel build.

Some modules decide finite statements with `bv_decide`, whose SAT calls carry a 120-second limit
(for example `QuietCompact.lean`). On an overloaded machine such a lemma can fail with
`The SAT solver timed out while solving the problem.` That is a resource limit, not a proof error:
rerun on a quiet machine. It happened once in the records below.

## Records

All runs were made on the author's home server (Intel i7, Ubuntu, Lean 4.24.0 via elan), with the
archive extracted fresh and no build products present.

| Date | What ran | Resources | Result | Record |
|---|---|---|---|---|
| 2026-12-24 | Extended build from the JointRank checkpoint: this project's `Lower76` and `TwelveInput` targets plus a bridge audit of 11 roots that imports `MC.interval76` | 6 threads, 14 GB, machine shared with other heavy builds | failed at `QuietCompact.lean:111`: SAT timeout (see above); nothing else failed | not kept |
| 2026-12-24 | same, rerun | 8 threads, 14 GB, quiet machine | exit 0 in 1 h 18 min; `Verified 11 roots, 21814 declarations`, standard axiom union | [`verification/2026-12-24-rebuild-lower76/verify-prior.log`](verification/2026-12-24-rebuild-lower76/verify-prior.log) |
| 2027-01-01 | `sh verify.sh` of this package, as shipped | 8 threads, 14 GB | exit 0 after 1 h 10 min (8 threads, 14 GB, node i7). Final lines: Verified 275 roots, 37997 declarations; Axiom union propext, Quot.sound, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler; Matched 1180 forests, minimum gain 4; Lean audit and independent checks passed. | [`verification/2027-01-01-verify-sh/verify-own.log`](verification/2027-01-01-verify-sh/verify-own.log) |

`lean/checks/route98-verification.log` is the author's own run log shipped with the archive
(275 roots, 37,997 declarations, 1,180 forests).
