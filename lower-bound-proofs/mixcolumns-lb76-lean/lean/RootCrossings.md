# AES MixColumns · Repeated projections and cancellation

**The unrestricted minimum remains between 76 and 88 two-input XOR gates.** Lean now proves that a circuit with at most 17 entries and relevant quiet auxiliaries combined must contain two actual roots that agree on stripes 0, 3 and 7 but disagree on stripe 1 or 2. The proof allows quiet helpers made by cancellation, earlier outputs as operands, arbitrary depth and fan-out, and repeated wire values.

The main consequence for the 76-gate analysis is that, when routes 5, 6 and 7 are clean, **one or two effective repeats are compulsory**. This includes the affected-block set {0,2,3} at every routed cost. The earlier 18-gate argument assumed distinct projected roots and needed a condition on spare gates. This result requires neither assumption.

The new top-level theorem is **Core.unrestrictedCrossing** in **CrossingCertificate.lean**. All names below are relative to **MC.Cut.Strip.Fold.Triad**, except names starting with MC. The archive includes the complete source tree. For a short Lean entry point, **checks/Use.lean** derives a pair of explicit wire masks and the conditional physical lower bound directly from these results.

## What the counts measure

A wire is a 32-bit linear form. Stripe j consists of input positions j, j+8, j+16 and j+24. The **key** of a wire is its restriction to stripes 0, 3 and 7. A wire with nonzero key is visible. Other wires are quiet.

| Symbol | Meaning |
|---|---|
| V | Number of gates whose result is visible |
| I | Entries, the visible gates with one quiet parent |
| A | Quiet gates touching stripe 1 or 2, excluding the four required stripe-2 output values |
| E | Entries whose quiet operand touches at least one of stripes 1, 2 and 4 |
| H | Projected helpers, the live gates that are not terminals |
| R | Number of root occurrences minus the number of different keys |
| D | Number of distinct pairs (key, restriction to stripes 1, 2, 4) among roots, minus the number of different keys |

The roots are the visible inputs and the results of visible gates other than entries. An entry preserves its visible parent's key. A live gate has two visible parents and a nonzero result on stripes 0 or 3. The 16 terminal projections appear in the definition of **Triple.terminal**. Thus V and A count disjoint gate sets, I is part of V, E is part of I, and D ≤ R. Repeated keys can increase R without changing D. Even D can count a change confined to stripe 4. The theorem about actual disagreement explicitly requires stripe 1 or 2.

## Unrestricted results

| Hypothesis | Conclusion | Lean declaration |
|---|---|---|
| Any correct program | D + I + A ≥ 16 | Exterior.jointEffective |
| Any correct program | V ≥ 31 + I + R, or at least 33 + I + R if H ≤ 10 | Exterior.overVisible |
| Any correct program | V + A ≥ 47, rising to 49 if H ≤ 10 | Exterior.jointUnrestricted |
| I + A ≤ 17 | Two actual roots agree on the key and differ on stripe 1 or 2. Also D ≥ 1. | Exterior.crossing |
| Roots with equal keys always agree on stripes 1 and 2 | I + A ≥ 18 and V + A ≥ 49 + R, rising to 51 + R if H ≤ 10 | Exterior.stableOf and Exterior.costsIfStable |
| V + A ≤ 47, or H ≤ 10 and V + A ≤ 49 | I = 15, A = 0, R = D = 1. All four stripe-2 outputs use visible cancellation and the single correction has the restricted form below. | Exterior.exactJointVisible |
| V ≤ 45 | At least five helpers mix stripes 0 and 3, and A ≥ 4 | Core.floorFive |

The 47 and 49 bounds count part of the circuit. They cannot be added to the old 76-gate lower bound. The equality statements give necessary conditions. No existence claim is made at equality.

## Why cancellation inside a quiet helper is covered

The four required output bits are 2, 10, 18 and 26. Assign the four names 1, 2, 4 and 8 in that order. Combining requests by XOR gives the following eight distinct input signatures.

| Input stripe | Byte 0 | Byte 1 | Byte 2 | Byte 3 |
|---|---:|---:|---:|---:|
| 1 | 9 | 3 | 6 | 12 |
| 2 | 14 | 13 | 11 | 7 |

**Trace both kinds of request.** Start with four quiet requests and process gates backwards. At a visible entry move the visible request to its visible parent. When the entry is counted by E, also put its name on the quiet operand. At a requested quiet gate, merge the names of all requests there and send the merged name to both parents. If both parents are visible, this creates two visible requests with the same name and key. They enter the same calculation as requests from the four outputs. This operation also handles a quiet auxiliary computed by cancellation.

**Keep track of the cost.** Let Q and W be the numbers of pending quiet and visible requests. Let U count recorded names beyond 0, 1, 2, 4, 8. Let n be the number of unprocessed stripe-2 output gates with visible parents. Let B count the unprocessed gates in E, A and the four stripe-2 output gates. The quantity used by **Exterior.stepLedger** can be written as

$$
U + Q + \max(0,W+2n-3) + B - 2n.
$$

Lean writes the inequalities with the last subtraction moved to the other side. The term 2n reserves two visible requests for each remaining cancellation output. A new nontrivial name requires a merge. The visible names have total XOR zero, so once just three are left any pair combines to the third. This accounts for the subtraction of three. **JointWork.lean** checks the changes in requests, the eight input signatures, the two span conditions and the budget at each kind of gate.

**Close the trace.** Suppose roots with the same key agree on the eight input coordinates. Requests remaining at the roots cancel on these coordinates, even when the complete 32-bit values differ. Each of the eight required input names involves at least two outputs. It needs either a recorded name and an input occurrence, or at least two input occurrences. The eight names are distinct, so the sum of the name count and the relevant occurrence count is at least 16.

A separate span calculation needs four more occurrences for stripe 4. Counting stripe 6 as well raises this extra requirement to seven, with credit for the I − E entries skipped in the trace. When a quiet helper comes from two visible parents, its stripe-4 and stripe-6 coordinates are generated by earlier entry labels. **JointSpan.lean** and **JointSpanSeven.lean** prove that the span remains covered when that helper is removed.

For a fresh circuit with n ≥ 2 at the start, the initial quantity is at most E + A + 5. The final lower bounds are 20 and 23 − (I − E). Consequently **E + A ≥ 15** and **I + A ≥ 18**. This is **Exterior.jointBoth**.

**Discharge the hypotheses.** If I + A ≤ 17, then A ≤ 2 and at least two stripe-2 outputs must be computed by visible cancellation. This follows from the 14-entry span bound, the extra dimension forced by a stripe-2 cancellation, and the four-gate inequality in **AuxFour.lean**. For an arbitrary submitted program, Lean selects a fresh sublist with the same outputs. The counts cannot increase and any agreement of the original roots is inherited by that sublist. This proves **Exterior.crossing** for the unrestricted model in **Model.lean**.

## What one correction can do

When R + I + A = 16, there are no relevant quiet auxiliaries and just one repeated projected root. Its two full wire masks differ by some mask x. Lean builds a history of binary merges from two copies of each endpoint name. A correction has a signature r telling which of the four outputs use x. The allowed values of r are 5, 10 and 15, corresponding to output pairs {2,18}, {10,26}, or all four. Only one of these three signatures can occur in that history.

The mask x must touch at least four of the eight input coordinates, including at least two on stripe 2. If exactly two are on stripe 2, exactly two are on stripe 1. The full constraints are **Exterior.tightRole** and **Exterior.Palette.allowed**. With one extra unit of budget the restriction weakens to **Exterior.Palette.Spare.permitted**. In particular at least two coordinates are needed, including at least one on stripe 2.

## Physical size 76

A route is clean when every gate result charged on it stays within its allowed input window. For routes 5, 6 and 7 these windows are {4,5}, {5,6} and {6,7}. Affected blocks group the routes as {0,1}, {2}, {3,4}, {5}, {6}, {7} and use the first number as the block name. A block is affected if one of its routes violates that condition. See **LensLocal.lean** and **LensCore.lean**.

Write b = 1 when the paid stage on stripe 4 is nonempty, and b = 0 otherwise. For clean routes 5, 6 and 7 a separate physical count gives

$$
62 + D + E + A + b \leq |F|.
$$

The four-output argument gives E + A ≥ 15 when there is no disagreement and at least two outputs are visible cancellations. At 76 the earlier route bounds force at least two such outputs. This would require 77 gates, so a discrepancy is compulsory. Since E ≥ 12, we get

$$
1 \leq D \leq 2, \qquad D+E+A+b \leq 14.
$$

**Core.real76External** proves this on the submitted list. **Core.real023** specializes it to affected blocks {0,2,3}. In **Exterior.RealBoundary** the remaining cases are constrained as follows.

* D = 2 forces R = 2, I = 15, E = 12, A = 0 and zero stage or spare charge in **TwoHoles.full**.
* D = 1 gives the single-correction restriction at budget E + A. The alternative is a spare gate that makes a relevant quiet auxiliary by visible cancellation, with R = 1, I = 15, E = 12 and A = 1.
* Equality in D + E + A + b ≤ 14 forces at least seven high-only interior gates. Every wire active on stripe 0 or 3 then has even parity on stripe 7.

There is a second reduction at physical size 76 and routed cost 96. Routed cost can count one physical gate several times. **Core.routesTight** proves that three affected blocks must be exactly {0,5,7} or {3,6,7}, with one branch block and minimum bundle cost 89. The four-block alternative has no branch blocks. It needs four independent imports, a repeated stripe-7 import, or three imports X, Y and X XOR Y on stripe 7 in blocks 2, 5 and 6. Without stripe-7 imports the four independent imports use at least three distinct stripes. **ForestPaths.md** defines the routing conventions and gives earlier bounds.

## What is open

**Core.crossingCertificate** maps any implementation of size at most 87 to a program no larger than it satisfying **Core.CrossingObstruction**. **Core.optimalIffNoCrossing** proves the equivalence between optimality at 88 and nonexistence of such a program. The nonexistence statement is open. The 76-gate cases above remain candidates. Even eliminating size 76 would still leave 77 through 87 to exclude. The verified upper witness uses 88 gates.

## Verification

Use Lean 4.24.0, Lake, Python 3.11 or newer, GNU sha256sum and a POSIX shell. In the extracted project directory run

    sh verify.sh

The archive includes 1,399 Lean modules, with 79 added in this checkpoint. The supplied build log records an incremental Lake build. A clean build takes longer. The audit checks the statements and axiom dependencies of 370 declarations. The project uses native evaluation and depends on Lean's compiler for those computations. The audit reports propext, Quot.sound, Classical.choice, Lean.ofReduceBool and Lean.trustCompiler. It reports no sorryAx.

**checks/crossings.py** independently replays the request count and checks each of the five circuits on all 32 basis inputs against byte arithmetic. The two larger stress tests deliberately generate a quiet auxiliary by cancellation. One also creates a pair of actual roots with different values on stripes 1 and 2.

| Circuit | Gates | V | I | E | A | R | D |
|---|---:|---:|---:|---:|---:|---:|---:|
| Upper witness | 88 | 51 | 15 | 12 | 9 | 0 | 0 |
| Short projection example | 103 | 51 | 16 | 12 | 16 | 0 | 0 |
| Sharp projection example | 106 | 49 | 15 | 11 | 21 | 0 | 0 |
| Stable stress case | 148 | 93 | 36 | 32 | 11 | 0 | 0 |
| Displaced stress case | 151 | 95 | 36 | 32 | 12 | 1 | 1 |

The verifier also replays **checks/components.py**, a separate exploration of an abstract model with the endpoints divided among components. It checks 25,410 model states. Its extra restrictions are not used in any Lean proof. The package includes the preceding reports for reference. Their verification commands and module counts describe earlier checkpoints.
