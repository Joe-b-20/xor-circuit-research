# AES MixColumns in Lean 4 · Joint projections and shared values

**The verified unrestricted interval remains \(76 \le L \le 88\).** The 88-gate witness has depth five. We have eliminated two of the three possible affected block sets for a selected 76-gate minimum with routed cost 95. The last set at that cost, higher routed costs, and the overall exclusion of 76 through 87 gates remain open.

The model in `Model.lean` starts with the 32 single-bit masks. Each gate takes the XOR of two available values. The targets are the 32 bit rows of forward AES MixColumns, with first byte row [02,03,01,01], reduction byte 0x1b and little-endian bit numbering. Depth, fan-out, cancellation, repeated values and output reuse are unrestricted.

## What the main theorem says

`Core.jointCertificate` in `JointCertificate.lean` starts from **any** correct circuit of size at most 87. It extracts one shortest circuit F, breaking ties first by total nonstage ancestor counts across six blocks, then by operand creation times. The same F satisfies the previous cut constraints and the new joint and one-sided inequalities for all admissible choices of windows. The proof establishes the existence of this choice.

`Core.optimalIffNoJoint` proves the equivalence

\[
\mathrm{Optimal88}\quad\Longleftrightarrow\quad
\neg\exists F,\ \mathrm{JointObstruction}(F).
\]

The right side is the outstanding proof obligation. In particular, the definition of an obstruction retains the requirement that F computes MixColumns.

## Elimination at the 76-gate boundary

A stripe is one bit position across the four input bytes. We group output bit positions into six blocks.

| Block | Positions | Input stripes for the group |
|---|---|---|
| 0 | 0, 1 | 0, 1, 7 |
| 2 | 2 | 1, 2 |
| 3 | 3, 4 | 2, 3, 4, 7 |
| 5 | 5 | 4, 5 |
| 6 | 6 | 5, 6 |
| 7 | 7 | 6, 7 |

The stage starts with the inputs and closes chronologically under gates with stage parents and a result confined to one stripe. A block is affected when a gate used on one of its routes has a component outside the route's window. Routed cost counts physical gates plus repeated route charges. At 76 gates, cost 95 means 19 repeat charges.

| Previously possible affected blocks at 76 and 95 | Lean result |
|---|---|
| 0, 3, 5 | Eliminated by `Fifth.no035` |
| 0, 3, 7 | Eliminated by `Seventh.no037` |
| 0, 2, 3 | Required by `Physical.only023` |

**Why 0, 3, 5 fails.** The stripe-4 stage cost, the incoming information charge and the remaining outside gates sum to at most 14. The first two terms are at least 2 and 11. Three stripe-4 gates leave a missing pair and no way to supply it. Two leave two missing pairs whose XOR is also missing. With no spare gate, the extra stripe-5 information cannot cover both. With one spare, both pairs would need the same gate, and the required parent order is impossible. See `FifthLedger.lean` and `No035.lean`.

**Why 0, 3, 7 fails.** At least 42 distinct gate results touch stripes 0, 3 or 7. The disjoint counts are 14 from incoming rank on stripes 1, 2, 4 and 6, at least 23 from the two side projections, and five from the four stripe-7 signatures and the first stripe-7 stage pair. The clean routes for 2, 5 and 6 and associated stage costs require another 35 gates. This gives \(42+35=77\).

**What 0, 2, 3 would require.** At most nine gates count as helpers in the projection onto stripes 0, 3 and 7. Each of blocks 0 and 3 needs at least five. Hence an actual helper occurs in both ancestor sets. Each side must import information from the opposite stripe. At least one side has exactly two unbranched entries carrying the same nonzero stage value from the opposite stripe. If both sides are unbranched, every jointly selected helper has value \(X\oplus Y\oplus H\) with fixed X and Y and only the stripe-7 part H varying. See `DoubleLow.lean`, `MutualStripe.lean` and `OpposingBands.lean`. Any other affected set at 76 needs routed cost at least 96 and at least 20 repeat charges.

## A simultaneous test for every size

Split the blocks into two groups. Independently choose stripe windows M and N retaining all inputs needed by each group. Set the bits outside each window to zero. A nonstage gate has a live copy on a side if that side uses it, both projected operands are nonzero, and the result lies outside zero and the stage.

| Symbol | Count or meaning |
|---|---|
| D | Physical nonstage gates with no live copy on either side |
| V | Gates live on both sides with different projected results |
| A | Gates live on both sides with different ordered operand pairs |
| S | Shared nonstage gates with two nonzero, unequal projected results, including gates whose operands vanish on a side |
| R | Binary rank of the XOR differences of those result pairs in S |
| d | \(\lvert S\rvert-R\) |

For **any fresh correct circuit** of size g, Lean constructs a correct circuit of size \(g'\) satisfying

\[
g'+D\le g+V,\qquad V+R\le |S|,\qquad 2A\le d(d+1).
\]

Freshness means each gate produces a previously unavailable value. The rebuild computes the two projected programs and retains one copy of equal results. The difference labels are spanned by gates with a projected operand missing on at least one side. Such gates cannot contribute to V. Thus \(D+R>|S|\) guarantees a strict shortening. In the selected minimum, any nonstage ancestor changed by a side's projection also forces \(D<A\). See `PairedRebuild.lean`, `JointImages.lean` and `ParallelPrice.lean`.

For the earlier **one-sided** test, let d be the number of mixed shared gates minus the rank of their exterior parts and let A count live shared gates with a changed operand. `Spill.strictNullityPrice` strengthens the bound to \(2A<d(d+1)\) whenever any mixed gate exists. Two independent relations allow at most two altered gates and one exclusive erasure. Two exclusive erasures in a leaking cut require at least three relations.

`ReaderPrice.lean` bounds the number of exclusive readers of an available value x by the number of distinct active inputs y carrying a chosen exterior bit of x for which \(x\oplus y\) is unavailable to the exclusive program. `NestedFour.lean` treats a shared mixed root whose other mixed gates are children with the same exterior. With exactly three such gates, some block inside the group requires four more mixed gates internal to the group. The two sets are disjoint.

## Arbitrary overlapping output groups

`ValueFamily.lean` and `FamilyImages.lean` allow any finite cover of the 32 outputs. For each cover choose one program per group, minimizing the number P of distinct computed values outside zero and the inputs, then minimizing the total number W of gate occurrences. Different groups can compute the same mask with different operands.

Lean proves \(P=L\). Concatenate the programs in valid evaluation order, keep the first realization of each value and remove free values. Conversely every group can use a copy of a shortest circuit. The auxiliary programs can depend on the cover.

Any valid replacement that reduces W **must increase P**. In particular, apply a separate linear map to each program that preserves its own targets and sends every input to an input or zero. Delete XORs with a zero operand or free result. If even one occurrence disappears, then for new counts \(P',W'\),

\[
(W-W')+(W'-P')<W-P.
\]

This counts repeated values across arbitrary groups without charging one gate independently to multiple cuts. The proof does not assume that the same physical circuit optimizes every cover.

## Controls and reproduction

Ten circuits were tested on 2,504 ordered split and window choices each. Of 25,040 replays, 2,078 shortened their circuit. The joint rank bound guaranteed 1,880 of them. In 668 ordered cases neither corresponding one-sided replay shortened the circuit. These are regression tests. The smallest result was 88.

On the synthetic 131-gate example, none of the 910 one-sided tests shortened it. For block 0 versus the rest, omit stripe 3 on the left and stripe 0 on the right. Each separate rebuild costs 133. Jointly \(D=4,V=A=2,|S|=6,R=3\). Rank guarantees at most 130 and the value count gives 129, attained by the replay in `checks/jointonly.json`.

The archive has 1,213 top-level Lean modules, including 58 additions. With Lean 4.24.0, Lake, Python 3.11 or newer, a POSIX shell and GNU sha256sum, run the following in the extracted project directory.

```sh
sh verify.sh
```

The script checks file hashes, builds `JointCertificate`, audits 156 declarations and compares the output of ten Python scripts with the stored JSON. The bundled build log is incremental. The axiom audit found no `sorryAx`. Dependencies include `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool` and `Lean.trustCompiler`. The proof uses native evaluation and trusts the Lean compiler. The Python experiments supply no premises to the Lean proofs.

Start with `Model.lean`, `Witness.lean`, `JointCertificate.lean` and `checks/Audit.lean`. The reports `Previous.md`, `GlobalSharing.md` and `ThreeBlocks.md` describe earlier versions and their own reproduction instructions.
