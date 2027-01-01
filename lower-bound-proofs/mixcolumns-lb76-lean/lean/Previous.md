# AES MixColumns and the rank of shared XOR gates

**The unrestricted Lean result is still \(76\le L\le88\).** An 88-gate implementation at depth five is verified. Excluding every implementation with 76 through 87 gates remains open.

The main advance is a constraint on **every cut of one suitably chosen minimum circuit**. If a cut uses any mixed gates, the portions of those gates lying outside the selected input window must satisfy at least two independent linear relations. This holds even if arbitrarily many other gates cross the cut.

## What is being minimized

The model in `Model.lean` starts with the 32 single-bit masks. Each gate XORs two available masks. The outputs are the 32 rows of forward MixColumns with first byte row [02,03,01,01], little-endian bit numbering and reduction byte 0x1b. Cancellation, output reuse, repeated values, unlimited fan-out and arbitrary depth are allowed.

Suppose there is an implementation of size at most 87. Choose a shortest one. Break ties first by minimizing the sum of the six blocks’ nonstage ancestor counts, then by minimizing the sum over gates of the later creation time of their two operands. Lean proves this choice exists. Call the result F. The circuit being challenged need not satisfy the tie-breaking conditions. The same F satisfies all the cut constraints simultaneously.

A stripe is one bit position across the four input bytes. The stage starts with the inputs and includes a gate when both parents are in the stage and its result is confined to a single stripe. Group the output bit positions as follows.

| Block | Output bit positions | Required input stripes |
|---|---|---|
| 0 | 0, 1 | 0, 1, 7 |
| 2 | 2 | 1, 2 |
| 3 | 3, 4 | 2, 3, 4, 7 |
| 5 | 5 | 4, 5 |
| 6 | 6 | 5, 6 |
| 7 | 7 | 6, 7 |

Choose any group B of these blocks and any union M of stripes containing its required inputs. A shared gate is a nonstage gate on operand paths to both selected and unselected outputs. Include paths whose contributions cancel. The exterior of a value is the part outside M. A mixed gate is shared and has nonzero parts inside and outside M.

## The cut inequalities

Projection sets the exterior bits to zero. A projected XOR is live if both projected operands are nonzero and its projected result is neither zero nor already in the stage.

| Symbol | Count |
|---|---|
| \(b\) | All shared gates |
| \(m\) | Mixed gates |
| \(r\) | Binary rank of their exterior masks |
| \(d=m-r\) | Number of independent XOR relations among those masks |
| \(E\) | Exclusive nonstage gates on the selected side whose projected XOR is no longer live |
| \(K\) | Mixed gates with a live projected XOR |
| \(A\) | Shared gates with a live projected XOR and at least one changed operand |

If a nonstage ancestor of B has any exterior bit, `Core.cutInequalities` proves

\[
d\ge2,\qquad E\le d,\qquad E<A\le \frac{d(d+1)}2,\qquad b\ge r+E+1.
\]

The hypothesis follows in particular when \(m>0\). Lean states the rank conditions using any independent list in the exterior span, so one may take a basis. The price for changed gates depends only on the number of relations. With two relations, at most three shared gates can count toward A, regardless of the total number of mixed gates.

When \(m=3\), at most one exclusive gate disappears. The three mixed gates all have the same nonzero exterior mask T. Every active input to the exclusive program and every operand and result in it has exterior zero or T. When \(E=d\) and there is leakage, a shared gate must XOR two different mixed gates with identical exteriors to obtain a local result. The proof identifies both parents.

## Why one relation cannot suffice

1. **Projection must change some live shared computation.** If the selected side uses an exterior bit, projecting the selected programs removes at least one ancestor occurrence. If \(A\le E\), combining the projected programs with the untouched side would improve size or the ancestor tie-break. Thus \(A>E\).
2. **Each changed equation gives a relation.** Its nonzero exterior labels form an equal pair or a triple summing to zero. Two distinct equations have distinct relations. Otherwise they share two wire values, which determine the entire XOR equation. With one independent relation there can be only one such equation, forcing \(E=0\).
3. **Look at the inputs actually read by exclusive gates.** With no erasures, a nonlocal input must be mixed. Its exterior must lie in the span of the other mixed exteriors, since otherwise a linear change of variables could remove it. With just one relation, only participants in that pair or triple can supply nonlocal inputs. The XOR of any two participants is already available outside the exclusive program. A second linear substitution then rules out every nonlocal input.
4. **Trace back through shared gates.** A local shared result cannot hide the sole changed equation. If it did, an equivalent XOR of earlier ancestors would improve the last tie-break. Propagating locality back from the targets now contradicts the assumed exterior bit.

The main files for this argument are `PortDepend.lean`, `OneRelation.lean`, `SpillUnique.lean`, `UniqueImpossible.lean` and `DoubleRank.lean`. The general bound on A in `NullityPrice.lean` chooses an exterior basis. Each changed equation uses at least one of the d mixed gates outside that basis. Equations using just one have a unique such label. The others consume distinct unordered pairs, giving \(d+\binom d2\) possibilities.

## A test that can actually shorten a circuit

Call a circuit fresh when no gate repeats a value that is already available. For **any fresh, correct circuit** F, `Spill.physicalPrice` and `Spill.rankPrice` give a chronological rebuild G computing all 32 outputs with

\[
|G|+E\le |F|+K,\qquad K+r\le m,\qquad |G|+E+r\le |F|+m.
\]

Compute selected values under projection and retain the original values needed on the other side. A shared result that is already local can use a single implementation. The mixed gates with a zero projected operand supply a spanning set of exterior labels. These gates cannot also incur a live projected copy. Hence \(E+r>m\) guarantees a strict shortening. The two-relation theorem separately excludes patterns from the selected minimum even when this particular rebuild grows.

For example, the 104-gate synthetic control has a cut at block 5 with \((m,r,E,K)=(4,3,0,1)\). Its four exterior labels are input bits 0, 0, 7 and 3. The rebuild takes 105 gates. Only one independent relation exists, so this cut is impossible in F. This example illustrates the difference between the two tests.

A separate source test in `ObstructSpan.lean` drops other active inputs whose XOR with the tested input is already available. In `checks/extra.py`, the older span test passes on block 5 of a modified 90-gate circuit. For input 20, dropping wires 41, 90 and 101 reduces the rank from eight to seven. The new test detects the defect and the script verifies an 89-gate rebuild.

## Other structural restrictions

For any single block, suppose at most three gates in total cross the cut and at least two shared XORs have both projected operands nonzero with at least one operand changed. Then the shared computations must be a chain \(a=u\oplus t,\ b=a\oplus x,\ c=b\oplus y\), where \(u,x,y\) are local stage values and \(t\) is an exterior stage value. Exactly one exclusive gate disappears. Only c is read as a mixed input by the exclusive program, in exactly one gate. Computing its projected value from the stage costs exactly two XORs. See `PivotChain.lean`, `ChainPorts.lean`, `LastReader.lean` and `DecodeCost.lean`.

The stage itself satisfies a closure rule. When the XOR of two stage values occurs anywhere in F and is confined to one stripe, it already belongs to the stage. Once a stripe has four paid stage gates, every wire supported there is in the stage. See `StagePair.lean` and `PureLimit.lean`.

## What changed at 76 gates

Routed cost counts the stage once, followed by charges in the output programs. Reuse can charge one physical gate multiple times. A block is affected when a charged nonstage value changes under its position’s local projection.

**Only for 76 gates and routed cost 95**, the earlier eight candidate affected sets fall to four by projection and stage counts. For the selected minimum, the set {0,3,6} would force all four stripe-5 pairs needed at position 6 into the stage, contradicting the stage budget. The three remaining candidates are necessary possibilities, with no claim of realizability.

| Affected blocks | Maximum gates outside the counted classes |
|---|---:|
| 0, 2, 3 | 3 |
| 0, 3, 5 | 1 |
| 0, 3, 7 | 1 |

The classes cover the stage, gates taken by the three clean single-position blocks, results touching stripe 0 or 3, results touching stripe 7 together with 1, 2 or 4, and primary outputs of the third affected block besides 0 and 3. See `Physical.spareBound` and `LastPressure.spareGate`. At up to 77 gates and cost 95, the unbranched case forces {0,2,3} and at least one paid stage gate on stripe 7. Higher routed costs remain open.

## Reproduction and trust

The archive includes 1,155 top-level Lean modules, seven independent Python check scripts with expected results, and the build and audit logs. Use Lean 4.24.0 with Lake, Python 3.11 or newer, a POSIX shell and GNU sha256sum. Extract the project, enter its directory and run

```sh
sh verify.sh
```

The script checks SHA-256 hashes, builds `CompleteCuts`, audits 116 declarations for axiom dependencies and reproduces the control data byte for byte. The included build log is incremental. A fresh build takes longer. The audit found no `sorryAx`. The lower-bound proofs use Lean’s native computation facilities, including `Lean.ofReduceBool` and `Lean.trustCompiler`, as well as `propext`, `Quot.sound` and `Classical.choice`.

The rank replay covers 910 combinations of selected blocks and admissible masks on each of six circuits. All 5,460 rebuilds computed all outputs. Of those, 257 shortened their input circuit. None went below 88. These are regression checks on six circuits.

Start with `Model.lean`, `Witness.lean`, `CompleteCuts.lean` and `checks/Audit.lean`. The namespace for the main results is `MC.Cut.Strip.Fold.Triad.Core`. The files `Previous.md` and `ThreeBlocks.md` preserve earlier reports. Their candidate counts and reproduction instructions refer to those earlier versions.

**Remaining proof obligation.** `allCuts` extracts a single `CutObstruction` from any circuit with at most 87 gates. `optimalIffNoCuts` proves that ruling out every such obstruction is equivalent to unrestricted optimality. That exclusion is still open. Different cuts can reuse the same gate, so their costs cannot simply be added.
