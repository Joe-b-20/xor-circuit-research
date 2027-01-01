# AES MixColumns · Four cancellation paths

**The unrestricted minimum remains between 76 and 88 two-input XOR gates.** This checkpoint proves new constraints on every circuit and excludes several families at the lower end of the interval. No circuit using 87 gates or fewer is known from this project. The proof of optimality is incomplete.

The main new argument starts with a mismatch. Four XOR paths through a forest can share edges in **at most five distinct ways** involving multiple outputs. One stripe of MixColumns needs **eight distinct patterns** on its input bits. Earlier outputs can be used as operands. The proof counts what it costs to reconcile the two numbers, including those earlier outputs.

## Results to use first

| Condition | Lean conclusion | Declaration |
|---|---|---|
| Any correct circuit | At least 45 gates have a nonzero projection onto stripes 0, 3, 7. The previous lower bound was 44. | Core.unrestrictedForest |
| Exactly ten projected helpers | At least 47 visible gates | TwoGap.Shear.allVisible |
| At most 45 visible gates | Exactly 11 projected helpers, at least four of them mixing stripes 0 and 3. All twelve quiet output rows require a gate with two quiet operands. | Core.boundary45 |
| Affected blocks contained in any of {0,3,5}, {0,3,6}, {0,3,7} | At least 78 physical gates for a fresh program, independent of routed cost | TwoGap.excludeThreeTails |
| At most 76 physical gates and affected blocks {0,2,3} | At least 97 routed gates, at least 21 repeated charges plus the number of absent gates, and every valid bundle costs at least 90 | Exterior.at76 |
| Same physical size and blocks, any routed cost | Stage gates on stripes 1 and 2, plus one if stripe 4 has any stage gates, total at most one | Exterior.oneSlot |
| 76 physical gates and routed cost 96 | The two alternatives in the next section | Core.routeFork |

Declarations in this table are under **MC.Cut.Strip.Fold.Triad**. In a fresh program each gate produces a value distinct from all previously available values, including inputs. The external model allows repetitions. A minimum program is fresh. The general count theorems apply directly to the submitted gate list, even with repetitions.

## What is still open

At physical size 76 the minimum possible routed cost is bounded below by 96. If equality holds, Lean proves this disjunction.

* Three affected blocks, exactly one of 0 and 3 among them, at most one branch block, and failure of the saturation condition.
* Four affected blocks, no branch blocks, and saturation.

Here saturation is the conjunction in **Allocation.lean**. It includes a valid bundle of cost 88, exact regional savings and restrictions on each affected region. It does not assert that there is a physical 88-gate solution of that structure. Neither alternative above is asserted to be feasible. Larger routed costs remain open, including 97 or more in the {0,2,3} case. Excluding all 76-gate programs would only raise the lower bound to 77. Sizes 77 through 87 would still need to be excluded.

**ForestCertificate.lean** contains the formal reduction. Given any implementation of size at most 87, **Core.forestCertificate** selects a program of no greater size satisfying **ForestObstruction**. The theorem **Core.optimalIffNoForest** states an equivalence with nonexistence of such programs. Its right-hand side is unproved. The 88-gate upper witness is in **Witness.lean**.

## Model and terminology

* A wire is a 32-bit coefficient mask. A gate XORs any two available wires. The inputs are the 32 coordinate bits. There is no depth, fan-out, cancellation or output-use restriction. The bit ordering, AES reduction byte 0x1b and output rows are defined in **Model.lean**.
* Stripe j contains bit j across the four bytes. A wire is visible if it has a nonzero bit in the union of stripes 0, 3 and 7. It is quiet otherwise. A visible gate with a quiet operand is an entry. All remaining visible gates are called interior gates in this report.
* A live gate has two visible operands and a result nonzero on stripe 0 or 3. A live gate producing one of the required projected low-side targets is a terminal. Other live gates are helpers. **ProjectionTen.md** gives the target table and the previous proof of the exact ten-helper lower bound.
* The stage is formed by retaining inputs, then every gate with a single-stripe result and both operands already retained. The paid count on a stripe counts its retained gates. **CutStage.lean** and **JointSplit.lean** define these tests.
* Routed cost counts stage gates once and charges the other gates on each required output route, with the exemptions in **RouteCore.lean** and **StripBox.lean**. A shared gate may be charged more than once. A bundle is a choice of gate lists for the eight projected computations, with a common starting stage, with additional sharing allowed from 0 to 1 and 3 to 4 as defined in **BundleCore.lean**. Blocks group the stripe routes as {0,1}, {2}, {3,4}, {5}, {6}, {7}, named by their first elements. A block is affected when a charged gate on one of its routes uses bits outside that route's window. The window at stripe i contains i and its predecessor modulo 8, plus stripe 7 at positions 1, 3 and 4, and stripe 2 at position 4. The exact windows and membership tests are in **LensCore.lean**, **LensLocal.lean** and **LensOrigin.lean**. Branch blocks are counted by **TrailPressure.lean**.

## Why visible gates cost more than the old bound

The projected circuit needs 16 live terminals and ten helpers. Four additional interior gates must provide the four stripe-7 triples. A separate span argument requires at least 14 entries. The old sum was 44.

With eleven or more helpers the sum is at least 45. At ten helpers a stronger fact applies. Choose an odd-parity four-bit vector e on stripe 7. Add e to the stripe-7 part of every wire whose stripe-7 parity is odd. This is a linear map over GF(2). Lean constructs the transformed inputs and restores the required outputs using no extra projected helpers. If a helper takes an operand whose only visible part is e, the transformation saves that helper. A saving would violate the proved minimum of ten.

It follows inductively that every wire with a nonzero stripe-0 or stripe-3 part has even stripe-7 parity. The required even stripe-7 vectors have rank three. Three more gates are needed in addition to the four odd triples, giving at least 26 + 7 + 14 = 47. See **Shear.lean**. The mixed-helper bound at 45 is proved in **ShearFour.lean**.

## What can be shared across the projection

The complementary projections of the visible targets span fourteen dimensions. They occupy stripes 1 and 4 in full and the even-parity subspaces of stripes 2 and 6. The remaining six bits are the two parities on 2 and 6 and the four bits of stripe 5.

Record the signature of each quiet operand used by an entry in these six coordinates. If there are 14 + e entries, the recorded signatures span at most e dimensions. Every result formed with at least one visible operand has its signature in that span. This includes a quiet result formed by cancelling two visible operands. The proof uses induction over wires and counts disjoint translates of the mandatory fourteen-dimensional space.

| Extra entries e | Maximum covered among the 12 rows on stripes 2, 5, 6 | Maximum covered among the 8 rows on stripes 5, 6 |
|---:|---:|---:|
| 0 | 0 | 0 |
| 1 | 4 | 1 |
| 2 | 5 | 2 |
| 3 | 6 | 4 |
| 4 | 8 | 6 |
| 5 | 10 | 8 |
| 6 or more | 12 | 8 |

Coverage means only that the signature is in the span. Each uncovered row needs a gate with two quiet operands. The four stripe-2 rows have the same signature, while the other eight signatures are distinct. **GateTable.lean** checks all 512 selections of the nine distinct signatures. **GateFront.lean** proves the rank bound and **GatePrices.lean** turns it into gate counts.

## The four-path contradiction

**1. Construct the forest.** Label each visible wire by its projection onto stripes 0, 3 and 7. An entry preserves this label. Draw an edge back to its visible operand and put its quiet operand on the edge. Acyclicity and the single predecessor at each entry give a forest. If the projected labels at the roots are distinct, equal projections belong to one tree. A cancellation within such a tree is the XOR of the edge labels along the path between its endpoints. Root uniqueness is a hypothesis of this argument. **GateUnique.lean** proves it in the tight case by projecting, eliminating repeated gates and reapplying the interior lower bound.

**2. Count sharing patterns.** Give the four paths the one-bit names 1, 2, 4 and 8. Start with two endpoints of each name. Move endpoints up the trees, combining their names by XOR when they meet. A name on an edge specifies which outputs use its label. Creating a new shared name consumes at least one endpoint. Once three remain, their XOR is zero and any pair combines to the third. With two left the names are equal. Thus at most 8 − 3 = 5 new shared names arise. **PathForest.lean** proves the counting invariant. **PathFive.lean** applies it to the four requests.

**3. Compare with the AES rows.** Use output bits 2, 10, 18 and 26 in that order. The following masks give the sets of outputs needing each input.

| Input stripe | Byte 0 | Byte 1 | Byte 2 | Byte 3 |
|---|---:|---:|---:|---:|
| 1 | 9 | 3 | 6 | 12 |
| 2 | 14 | 13 | 11 | 7 |

All eight masks are different and each has at least two set bits. At routed cost 96 with affected blocks {0,2,3}, the other bounds force exactly 15 entries, 26 live gates, seven high-only interior gates and all four stripe-2 outputs from cancellations. The entry labels are independent. There is at most one stage gate on each of stripes 1 and 2. At least six shared names are then necessary. This contradicts five. See **ExitBoundary.lean**, **SixSigns.lean** and **PathConflict.lean**.

**4. Charge construction and output reuse.** A more general proof traces the labels through auxiliary gates. The budget is the number of label occurrences plus the number of shared names. Replacing a used gate by its two operands increases this budget by at most one. Multiple requests at a gate can be combined first. An earlier output used by a later one induces a triangular change of coordinates with ones on the diagonal. Timing makes the change invertible, so distinct input patterns stay distinct. If a pattern becomes a singleton, an earlier output occurrence pays for it.

Eight distinct input patterns require a budget of at least 16 on stripes 1 and 2. At least seven other occurrences are needed for the rank on stripes 4 and 6. Since the forest can supply at most five shared names, the number of entries plus the number of relevant quiet auxiliaries is at least 16 + 7 − 5 = **18**.

This inequality is proved separately from the argument using independent entry labels. It allows repeated entry labels. The precise hypotheses of **TwoHoles.entryAux** in **TimedPrice.lean** are freshness and correctness, clean routes 5, 6 and 7, two quiet operands at every spare gate, all four stripe-2 outputs obtained by visible cancellation, and distinct root projections. A relevant auxiliary is a quiet gate touching stripe 1 or 2 whose result is not a stripe-2 output. The spare test in **LastPressure.lean** excludes stage and designated route gates, low-active gates, the separately charged high-side gates and the four designated output rows. The 18-gate bound has no gate-count cap.

In the {0,2,3} case at 76 gates, **TwoHoles.ordinaryLimit** shows that if all spare gates have two quiet operands, the one-slot limit also counts every spare gate. With distinct root projections there can be at most 32 interior gates and at least 11 helpers. Cases where roots repeat or spare gates receive visible operands still need separate arguments.

## Independent checks and controls

The Python check in **checks/forest.py** enumerates endpoint combinations and finds 420 possible sets of shared signatures in the merger calculation. Their maximum size is five. It checks all 543 acyclic binary feedback matrices on four outputs, including all output orderings. It also builds each circuit on all 32 basis columns and compares the results with byte-level AES. These computations are independent checks. The Lean theorems take no Python result as a premise.

| Control | Physical gates | Helpers | Visible gates | Entries | Entry rank |
|---|---:|---:|---:|---:|---:|
| Upper witness | 88 | 13 | 51 | 15 | 14 |
| Short projection example | 103 | 10 | 51 | 16 | 14 |
| Sharp projection example | 106 | 10 | 49 | 15 | 14 |

In all three controls, the extra signature rank is zero. None computes a quiet output by visible cancellation. The 88-gate control has routed cost 88. The routed lower bounds of 96 and 97 apply only under their stated physical-size hypotheses.

## Verification

The project uses Lean 4.24.0, Lake, Python 3.11 or newer, GNU sha256sum and a POSIX shell. In the extracted project directory run

    sh verify.sh

The archive contains 1,320 Lean modules including 48 new ones. The verification script checks the manifest, builds **ForestCertificate**, audits 306 declarations and replays 14 Python checks against their saved JSON. The included build log is incremental. A fresh build takes longer, particularly for the finite checks in **GiftBound.lean**.

All 306 audited declarations passed without sorryAx. The audit in **checks/Audit.lean** prints theorem statements and their axiom dependencies. Native evaluation uses Lean's compiler. The dependency set includes propext, Quot.sound, Classical.choice, Lean.ofReduceBool and Lean.trustCompiler. Earlier checkpoint notes are retained as historical reports. Their instructions and module counts describe those earlier versions.
