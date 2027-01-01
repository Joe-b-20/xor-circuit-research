# AES MixColumns in Lean · Excluding cost-88 plans at 76 gates

**The unrestricted minimum for forward MixColumns is still between 76 and 88 binary XOR gates.** The project verifies the 88-gate depth-five construction. The new result rules out an entire class of possible 76-gate circuits. It leaves the existence of any 76-gate circuit open.

## The main result

A *stripe* is one bit position across all four bytes. Start with the 32 inputs and keep each XOR result confined to a single stripe if both parents have already been kept. This collection is the circuit’s *stage*. It can depend on the order and the operands of gates, even when two circuits compute the same outputs.

An auxiliary plan keeps the stage and computes each of the eight output groups with a separate program. It permits limited sharing from group 0 to 1 and from 3 to 4. The cost counts the stage gates once and adds the eight program lengths. Each program may be redesigned completely within those rules. See `BundleCore.lean` for the exact sharing rule.

**If a 76-gate circuit exists, every valid auxiliary plan using its stage costs at least 89.** This is `QuietRoutes.plans89`. The verified 88-gate circuit admits a plan of cost 88. Consequently, no 76-gate circuit can have the same stage values in any order. The proof covers all other intermediates and all depths.

The same physical gate can appear in more than one program. A lower bound on the sum of those lengths therefore has a different meaning from a lower bound on the number of gates in the original circuit.

| Quantity | Verified witness | Necessary for a 76-gate circuit |
|---|---:|---:|
| Physical gates | 88 | 76 by hypothesis |
| Minimum auxiliary plan cost for that stage | 88 | At least 89 |
| Cost of the specific projected programs | 88 | At least 89 |
| Routed cost before discarding redundant projected work | 88 | At least 98 |
| Routed repetitions minus omissions | 0 | At least 22 |
| Affected blocks | 0 | At least 4 |

The witness has 26 stage gates. Its eight program lengths are 8, 8, 7, 11, 8, 7, 6 and 7. The independent check in `checks/routing.py` reconstructs these figures from the gate list.

## How eleven cases become impossible

The proof argues by contradiction. Assume a circuit with at most 76 gates and an auxiliary plan costing 88. The earlier physical lower bound forces exactly 76 gates. Any duplicate or zero gate would permit a shorter circuit, so the proof can use freshness here. The public theorem starts from `MC.Computes` without a freshness assumption.

Project each wire to stripes 0, 3 and 7. A nonzero projection makes a wire *visible*. All other wires are *quiet*. A visible gate with one quiet parent is an entry. A visible gate with two visible parents is charged. The high part of a quiet wire occupies stripes 4, 5 and 6, and its low part occupies stripes 1 and 2. The eight outputs in groups 5 and 6 depend on the high part alone.

| Cases left | What Lean proves | Main sources |
|---:|---|---|
| 11 | Stage counts, entries and the ways to supply the eight high outputs restrict the possibilities to eleven tuples. | QuietDouble.lean |
| 4 | At least one quiet helper mixing the low and high stripes is used in the ancestry of group 2. | ThreeLight.lean, FourClaims.lean, FourClosure.lean, MixedSeen.lean |
| 2 | For two of the remaining tuples, tracking the earliest of three pure high helpers excludes every allowed way of supplying the eight outputs. | SatThree.lean, ThreeServe.lean, ThreeCost.lean |
| 0 | A unique mixed helper cannot be a parent of the critical pure high results. This defeats both remaining tuples. | OnlyMixed.lean, NarrowClosure.lean |

### Why the mixed helper is required

If the low computation uses only local quiet wires, a transfer count and a rank bound leave three possible tuples. All three require four helpers for the eight high outputs, with no direct output available from the stage. Any cancellation of visible wires into the quiet region has zero signature. Here the signature consists of the four stripe-5 bits and the parity of stripe 6.

Every target has odd signature parity. Suppose one helper has zero signature. It cannot supply a target alone under the stage conditions. Pairing it with another helper can only supply a target matching that helper’s signature. Among the other three helpers let k have odd parity. Each odd helper can claim at most two targets and each even helper at most one, counting these matches. Each pair of opposite parity can supply one more. The total is at most

\[
2k+(3-k)+k(3-k)\le 7.
\]

All eight are required. Thus no helper has zero signature. The high computation must close under quiet parents. Projecting it to stripes 4, 5 and 6 now gives a separate program costing at least 22 gates by transposition. At least 49 visible gates and six gates confined to the low part are disjoint from those 22. Their sum is **77**. This contradicts the hypothesis in these cases.

### Why the last two cases fail

Both have fifteen entries and one mixed helper. If that helper has nonzero signature, it came from quiet parents. With no earlier mixed helper, its high component already existed on a pure high wire. Cancelling the low component to obtain that same high wire again would repeat a value. This chronological argument is `ShortCover.narrowParents` inside `QuietRoutes`.

With three pure high helpers and one direct output, even a relaxation can supply only six additional outputs. With four pure high helpers and no direct output, the parity argument above applies again to the pure helpers. The high computation then closes using pure high wires alone. The disjoint count again reaches 77.

## What every remaining candidate must do

The routed count charges a stage gate once and records uses of other gates along the output routes. The exact identity is

\[
g+\mathrm{repetitions}=\mathrm{routedCost}+\mathrm{omissions}.
\]

Group the eight positions into six blocks named 0, 2, 3, 5, 6 and 7. Block 0 contains positions 0 and 1. Block 3 contains 3 and 4. An affected block uses a non-stage value with a bit outside its permitted window. The branch count uses the precise test in `TrailPressure.lean`, which checks whether the single-channel condition fails or a fork exists. For a hypothetical 76-gate circuit let A count affected blocks and B count branch blocks. Lean proves

\[
\mathrm{routedCost}\ge 89+2A+B,\qquad \mathrm{routedCost}\ge 98.
\]

At least two blocks in each of {0, 3, 7} and {2, 5, 6} must be affected. This leaves **16 of 64 subsets**. The number counts subsets of labels. Each can describe many circuits.

At routed cost exactly 98, the sole branch is block 2. The affected set consists of block 2, either 5 or 6, and two of 0, 3 and 7. These are six possible sets. The best plan must cost exactly 89, and each affected block has one of the three forms in `Drop.Light`. A candidate outside those forms requires routed cost at least 99. Larger routed costs remain possible.

## Other exact results

| Computation | Minimum XOR gates | Lean theorem |
|---|---:|---|
| All 20 nonzero outputs after restricting inputs to stripes 0, 3 and 7 | 34 | Exterior.optimal34 |
| All 12 original outputs in groups 2, 5 and 6, with all original inputs available | 34 | MC.QuietMap.exact34 |
| Four outputs in any one of groups 2, 5 or 6 | 12 | MC.GiftTen.exactPrices |
| Same four outputs with one freely chosen extra linear input | 9 | MC.GiftTen.exactPrices |

The last lower bound holds for every choice of the extra input. An attaining choice has mask 0x35 in the eight coordinates ordered by stripes j−1 and j, four bytes per stripe. These optima do not add directly because computations can share gates. The accompanying `Sharing.md` explains the correction for sharing. In particular, a circuit with no cancellations from visible parents to a quiet result costs at least 82 gates.

## What remains open

`Core.endpoint76` packages the necessary conditions on the submitted circuit. `Core.nextPhysical` proves that excluding every instance of `Core.Endpoint76` would raise the physical minimum to 77. The package does not prove that exclusion. Even a proof of 77 would leave sizes 77 through 87 to address before claiming 88 is optimal. At the present boundary, the unresolved issue is whether the same physical gates can realize all the required sharing while respecting the stage, projection and chronology constraints simultaneously.

## Reproduce and audit

From the extracted `full` directory, use Lean 4.24.0 as pinned in `lean-toolchain`, Lake, a C compiler, Python 3.10 or newer and GNU sha256sum. The full build has 1,703 top-level Lean files. It can take substantial time and several gigabytes of disk space. Build products are excluded from the archive.

```sh
sh verify.sh
```

For the main theorem and dependency check alone, run

```sh
lake build Endpoint76
lake env lean --tstack=65536 checks/Check.lean
```

The original 1,622-module project was rebuilt from source, followed by incremental builds of 81 additional modules. The final build completed 1,750 Lake jobs. The audit traversed **275 theorem roots and 37,997 declarations**. Its axiom union is `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool` and `Lean.trustCompiler`. This includes compiler trust for finite proofs using `native_decide`. The audit rejects unexpected axioms, including `sorryAx`. The full verification script passed, including two independent enumerations that agree on 1,180 forests. The Python checks supply no Lean proof premises.

Start with `Endpoint76.lean`, `StageExclusion.lean`, `Route98.lean` and `NarrowClosure.lean`. The common namespace is `MC.Cut.Strip.Fold.Triad`. `Model.lean` defines the unrestricted program semantics, including cancellation, zero, arbitrary fan-out, reuse of outputs and arbitrary depth. `Lower76.lean` and `Witness.lean` contain the physical bounds.

The new module list is in `checks/triangle-modules.txt` and the run log is in `checks/route98-verification.log`. Other reports and logs are retained for their earlier arguments. Historical reports give counts and filenames from their respective versions.
