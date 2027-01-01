# AES MixColumns · Separation and routing

**The unrestricted minimum is between 76 and 88 inclusive.** This project eliminates routed cost 96 at physical size 76. It also proves that a 76-gate circuit admitting an auxiliary bundle of cost 88 must branch in block 2 or 6. Physical size 76 remains open.

Start with the report at the archive root and `SeparationResult.lean`. The exact target is `MC.Optimal88` in Model.lean. Theorem `Core.separationGoal` is an equivalence. Its right side still requires a proof.

## Reproduce

Use Lean 4.24.0 with Lake, a C toolchain, Python 3 and GNU sha256sum. No external Lean packages are needed. The stored lean-toolchain pins the version. Run from this directory.

```sh
sh verify.sh
```

The script checks the source manifest, builds the full target, runs the theorem audit in checks/Check.lean, type-checks the prior examples in checks/Use.lean and reruns the independent Python checks. The Python checks cover selected auxiliary enumerations. The Lean proofs do not import the Python outputs. For a Lean-only run use the following commands.

```sh
lake build SeparationResult
lake env lean --tstack=65536 checks/Check.lean
```

A fresh build is substantial. The verification script defaults to four Lean threads. For limited memory use `LEAN_NUM_THREADS=2 sh verify.sh`. The compact project is an independent, shorter check of the projection proof.

## Reading the proofs

Except for names beginning with MC, the declarations below live under `MC.Cut.Strip.Fold.Triad`.

| Statement | Source |
|---|---|
| Unrestricted semantics, replay, upper witness and existing lower bound | Model.lean, Witness.lean, Lower76.lean |
| Separation and even-parity price | AlignSeparation.lean, SeparateHelpers.lean, CleanClose.lean |
| Price from one or two inactive even values, including redundant programs | Seven34.lean, FeedAny.lean, NineHigh.lean |
| Four forced cancellations at the key floor and the block-7 branch | HighRelease.lean |
| Exact minimum of 12 for the four rows in group 7, with a 15-gate cancellation example | LocalSeven.lean |
| Exclusion of the three previous profiles, plus clean pair exclusions | SeparationCertificate.lean |
| Auxiliary plans, the two-way count and the required branch | PlanAt88.lean, JointForty.lean |
| Conditional bounds at 77 gates | CleanNext.lean, JointForty.lean |
| Original-list bounds, routed cost 97 and the remaining problem | SeparationResult.lean |
| Small usage examples and the dependency audit | checks/Check.lean |

To inspect the witness counts, run `lake env lean --tstack=65536 checks/Control.lean`. This separately checked file tests the 88-gate schedule's projection counts, stripe-7 parity and separation of stripes 0 and 3. For the archived 463-theorem audit, run `lake env lean --tstack=65536 checks/Audit.lean`. Its output matched checks/prior-audit.log byte for byte.

The file checks/new-modules.txt lists the 69 additions to the earlier 1,475-module project. Historical reports, including ThreeProfiles.md, describe the earlier proof state. Their open-case counts have been superseded. The old Lean modules are retained as dependencies.

## Verification scope

The baseline was rebuilt from source. The extended build used Lake's incremental dependency checks, including recompilation after the native module configuration changed. See checks/baseline-rebuild.log, checks/integration-*.log and checks/build.log. The final target completed with 1,589 Lake jobs. Replayed entries mean Lake reused checked dependencies. Neither compiled objects nor development scaffolding are included.

The audit checks that 46 selected declarations are theorems, traverses their dependencies and rejects any axiom outside the explicit list in checks/Check.lean. It also checks the two catalogue lengths. The 32,383 visited declarations include Lean library dependencies. The axiom union is propext, Quot.sound, Classical.choice, Lean.ofReduceBool and Lean.trustCompiler. The last two arise from native decision procedures. This proof therefore trusts Lean's compiler. No project axiom or sorryAx occurs in that audit. The historical audit and logs are kept separately in checks/Audit.lean and checks/prior-*.log.
