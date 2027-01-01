# AES MixColumns · Distinct projected values

The physical gate interval remains **76 through 88**. This version proves the unconditional three-stripe bound of 33 distinct new keys, raises the visible lower bound to 47 plus repetitions, and raises the joint subtotal to 50. The report `MixColumns-KeyCount.md` at the archive root explains the argument.

## Reproduce the result

Use the pinned Lean 4.24.0 toolchain, Lake, a C compiler, GNU sha256sum, a POSIX shell and Python 3.10 or newer. The project has no third-party Lean package dependency. Extract the archive and run from this directory.

```sh
sh verify.sh
```

The full build has 1,622 top-level Lean sources. A clean build can take significant time and disk space. The script defaults to four Lean threads. For more limited memory, use `LEAN_NUM_THREADS=2 sh verify.sh`. For the main theorem and dependency audit alone, run the following commands.

```sh
lake build KeyResult
lake env lean --tstack=65536 checks/Check.lean
```

## Where to start

The model in `Model.lean` accepts repeated values, zero, cancellation, free fan-out and arbitrary depth. The declarations for the new results use the prefix `MC.Cut.Strip.Fold.Triad`. Examples in `checks/KeyExamples.lean` apply them to submitted lists and the witness.

| Source | Main result |
|---|---|
| KeyResult.lean | `Exterior.unrestrictedPrices`, `priceStep`, the remaining `KeyCandidate` and `keyGoal` |
| ChargeRise.lean | `Exterior.overCost33` and `joint50` |
| Octet.lean, LowSeven.lean, ShearSeven.lean | Eight odd differences and at most seven mixed pairs at the former floor |
| ReachSpace.lean, RankTwoFull.lean, ThreeMixedRank.lean, SevenLarge.lean | Chronological reachability and the lower bound on mixed span |
| OneIncidence.lean, OneDemand.lean, SevenPairs.lean | The demand for mixed pairs with at most one pure helper |
| StrongIncidence.lean, NoFourColumn.lean, ColumnLimit.lean, OneMixedOnly.lean | At most one mixed helper at 27 live gates in a fresh circuit |
| EvenRise.lean, ChargeShape.lean | Exclusion of even nonzero inactive keys and the 13-helper count at 33 |
| DistinctMixed.lean, Unique33.lean, PriceThirtyThree.lean | Two distinct mixed low pairs, uniqueness for each odd difference and saturation of every odd change |
| Fifty.lean, QuietSix.lean | Three profiles at the joint floor and a separate count of helpers adjacent to quiet outputs |
| TightPlan.lean, ProfileConsequences.lean, QuietDouble.lean | Required branch, exact accounting and eleven remaining profiles for 76-gate circuits admitting a cost-88 plan |
| Lower76.lean, Witness.lean | Unrestricted physical lower bound and the 88-gate depth-five witness |

## Verification scope

This release uses an incremental Lake build on the earlier project. All 78 added source modules are listed in `checks/key-modules.txt`. The original 1,544 top-level Lean sources are unchanged. The full audit traverses 89 theorem roots and 35,311 declarations. The script also checks the usage examples, the witness measurements, the earlier independent regressions and the new `checks/key_sanity.py` finite cross-check. The latter independently checks selected small counting facts and the two-helper chronology example. Python does not supply Lean premises.

The audit rejects any axiom outside its explicit list. The reported union consists of `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The finite proof steps use `native_decide`. See `checks/verification.log` and `checks/key-audit.log`.

The sibling `compact` directory preserves the earlier 66-module demonstration of the witness and the 26-live separation theorem. Use this full directory for the new 33-key proof. `Separation.md` and earlier reports document previous checkpoints. The manifests exclude the build cache.
