# AES MixColumns · An exact lower bound for shared helpers

**The unrestricted gate count still satisfies \(76\le L\le88\).** Lean now proves that every forward MixColumns program needs **at least ten helpers in the projection onto stripes 0, 3 and 7**. Two complete AES circuits attain ten. This closes a specific sharing question. It also eliminates every 76-gate program with routed cost at most 95.

## What changed

| Quantity | Previous checkpoint | This checkpoint |
|---|---:|---:|
| Lower bound for projected helpers | 7 | 10, exact |
| Lower bound for live gates in this projection | 23 | 26, exact |
| Lower bound for the combined charge defined below | 34 | 37, exact |
| Gates with a nonzero part on stripes 0, 3 or 7, if stripe 7 has a stage gate | 42 | 45 |
| Physical gates if only blocks 0 and 3 can be affected | 78 | 81 |
| Minimum required routed cost at 76 physical gates | 95 | 96 |
| Possible affected block sets at 77 gates and routed cost 95 | 8 | 5 |

The last two rows give necessary conditions. No circuit with 76 or 77 gates has been found. At 76 gates, routed cost 96 and above remains open. The optimum of the combined charge is a different question from the minimum physical size.

## What exactly counts as a helper

The model starts with 32 single-bit inputs. Each gate XORs any two available values. The targets are the forward AES MixColumns rows in the standard bit basis with little-endian bit numbering, reduction byte 0x1b and first byte row [02,03,01,01]. The model permits arbitrary depth, fan-out, output reuse, cancellations and repeated values.

A stripe contains one bit position across the four bytes. Represent each wire by the four-bit masks \((u,v,h)\) it has on stripes 0, 3 and 7. A wire is quiet when all three masks are zero. A gate is **live** when its result has \(u\ne0\) or \(v\ne0\) and neither operand is quiet. Count the actual gates satisfying that test.

Each side has the same eight target bytes, written in hexadecimal.

| Low nibble | 3 | 6 | C | 9 | E | D | B | 7 |
|---|---|---|---|---|---|---|---|---|
| High nibble | 3 | 6 | C | 9 | 3 | 6 | C | 9 |

A live gate is a terminal if \(v=0\) and the byte \(h\Vert u\) is in this table, or if \(u=0\) and \(h\Vert v\) is in the table. All other live gates are helpers. At least 16 terminals are necessary. These definitions are in **SideDef.lean**, **SideTerminal.lean** and **JointHelpers.lean**.

The combined charge adds two disjoint counts to the live count. The first counts gates with a nonzero result on stripes 0 or 3 and a quiet operand. The second counts results that vanish on 0 and 3 but have nonzero parts on both 7 and the union of 1, 2 and 4. An earlier rank argument requires at least 11 such gates in total.

## Why sharing cannot reduce ten to nine

Each side separately needs five helpers, even with every stripe-7 value free. Adding those two bounds directly would allow a mixed gate to be counted twice. The new proof deals explicitly with that overlap.

**1. Track the information entering the opposite side.** Fix one side, say \(u\). Let \(p\) be its count of pure auxiliary gates, the live gates whose \(v=0\) and whose \(h\Vert u\) is neither free nor a target. Look at the helper gates with nonzero \(v\) which read an operand with zero \(v\). Choose a basis for the \(u\) masks of those operands and call its size \(r\).

Induction over the gates shows that every value with nonzero \(v\) has its \(u\) part in that span. Choose a linear map \(f\) from four bits to four bits sending each chosen basis mask to the corresponding high nibble. Compute the opposite side with high part \(h\oplus f(u)\). This preserves every required target on that side. For each basis gate the selected operand becomes zero, saving one gate. The opposite side still requires five helpers, disjoint from these savings and the p pure helpers. If the total helper count is m, then

\[
5+p+r\le m.
\]

See **MixAxis.lean**, **NibFit.lean** and **PureRank.lean**.

**2. Assume \(m\le9\).** The following four cases exhaust the positive values of p. A target obtained by cancelling the opposite component can be granted as an extra free value. Its low nibble has to lie in the span from step 1. The proof allows either two mixed parents or just one mixed parent paired with a wire that vanishes on the selected side.

| Pure helpers \(p\) | Consequence |
|---|---|
| 4 or more | Rank is zero or the inequality already fails. Without a mixed value, the two separate five-helper bounds add. |
| 3 | Rank is at most one. Every nonzero mixed low mask on this side is identical. The single-mask argument in **SimpleCross.lean** then requires five pure helpers. |
| 2 | Rank is at most two. Even granting both helpers and every target whose low nibble lies in that plane cannot generate the eight targets. **TwoSpace.lean** certifies the finite check. |
| 1 | Rank is at most three. At most five target low nibbles fit in that span. **SingleCost.lean** proves at least six extra targets are needed, even when the one helper is free. |

This applies in either direction. Consequently both pure auxiliary counts must vanish. See **NoPure.lean**.

**3. Count different pairs \((u,v)\) when both pure counts vanish.** At least three independent high masks are needed. Introducing this information through a high-only operand leaves the low pair unchanged. With no pure auxiliary gates, each of those introductions is a mixed helper that repeats a previously available low pair. Nine helpers therefore leave at most six different mixed pairs. This is the role of **NibThree.lean** and **InjectCount.lean**.

For one side, every target low nibble must now occur as a coordinate of a mixed pair or as the XOR of two first coordinates whose second coordinates agree. The same rule holds with the coordinates exchanged. Suppose there are a distinct first coordinates and b distinct second coordinates. Both are at least four because three coordinates and their three pairwise XORs cover at most six values. With at most six pairs, the first side can cover at most

\[
a+\binom{7-b}{2}
\]

distinct low nibbles. The binomial term is largest when all entries beyond the first in each column accumulate in one column. Since \(b\ge4\), covering eight requires \(a\ge5\). The other side can now cover at most \(b+1\le7\). This contradiction proves the ten-helper bound. See **LowNeeded.lean**, **RookBound.lean** and **JointTen.lean**.

**4. Transfer to the original model.** **AllTen.lean** extracts a fresh subprogram of any correct program, then lifts the counts to the original list by inclusion. Its theorem **TwoGap.allPrograms** has no minimality, routing or freshness hypothesis. It also gives at least 44 nonquiet gate results unconditionally.

## How sharp are the bounds?

| Complete AES program | Physical XORs | Helpers | Live gates | Combined charge | Nonquiet results |
|---|---:|---:|---:|---:|---:|
| Existing depth-five witness | 88 | 13 | 29 | 41 | 51 |
| First constructed example | 103 | 10 | 26 | 38 | 51 |
| Second constructed example | 106 | 10 | 26 | 37 | 49 |

**SharpTen.lean** proves full AES correctness for both new examples. **TwoGap.exactTen** and **TwoGap.exactPressure** certify the exact minima for these statistics. The 106-gate example attains all three minima simultaneously. The independent script **checks/exact_projection.py** also evaluates all three schedules on the 32 basis columns against a byte-level implementation.

The 88-gate witness spends 41 gates on this charge and 47 outside it. The 106-gate example spends 37 on the charge and 69 outside it. No universal tradeoff follows from those examples.

For a concrete next proof obligation let C be the combined charge and let R count all gates outside its three disjoint categories. An 87-gate counterexample with \(C=37\) has room for at most 50 other gates. At \(C=41\) it has room for at most 46. A proof of 88 would need to exclude both possibilities and every other split. A uniform claim that R is always at least 51 would fail on the verified 88-gate witness.

## What this excludes

The six output blocks group bit positions as 0 = {0,1}, 2 = {2}, 3 = {3,4}, 5 = {5}, 6 = {6} and 7 = {7}. A block is affected when a route uses a value with information outside its input window. A branch is a block failing the single-channel condition or containing a fork in its foreign information flow. The precise tests are in **LensLocal.lean** and **TrailPressure.lean**.

* **76 physical gates.** All programs would require routed cost at least 96 and at least 20 repeat charges. The last possible set at cost 95, {0,2,3}, contradicts the ten-helper bound. **OneExit.lean** also supplies a separate proof using uniqueness of the cancellation gate and a finite one-seed check. At *any* routed cost, if the affected set is {0,2,3}, block 2 must branch. At cost 96 it must be the only branch and the least regional program cost is 89.
* **77 physical gates at routed cost 95.** Exactly one block branches. The remaining candidate sets are {0,2,3}, {0,5,6}, {0,5,7}, {0,6,7} and {3,6,7}. In the first case block 2 branches, exactly ten projected helpers and 16 terminals occur, and the combined charge is 38. See **FiveShapes.lean**, **ExactShape.lean** and **OnlyTwo96.lean**.

A separate argument in **StrikeSpan.lean** uses multiple pairs of values differing by the same mask. In a minimum circuit, deleting fewer potential blocking inputs than the number of matched savings must leave that mask in the span of the remaining blockers and the targets. In the second synthetic 90-gate test, ordinary reader tests and all 2,504 two-sided rebuilds miss a saving. Three pairs allow two replacement computations and a verified 89-gate rebuild. Both synthetic examples are regression tests.

## Verification and remaining obligation

The main entry point is **ProjectionCertificate.lean** in namespace **MC.Cut.Strip.Fold.Triad.Core**. It proves that any circuit with at most 87 gates would yield one minimum circuit meeting all the stated necessary conditions. **optimalIffNoProjection** proves that excluding every such witness is equivalent to unrestricted optimality. That exclusion remains open.

The archive contains 1,272 top-level Lean modules, 59 additions since the last checkpoint, and build and audit logs. Use Lean 4.24.0 with Lake, Python 3.11 or newer, a POSIX shell and GNU sha256sum. From the extracted project directory run

    sh verify.sh

This checks the hashes, builds the main theorem, audits 248 declarations and compares 13 Python calculations to their expected JSON results. The included build log is incremental. A fresh build takes longer, including several minutes for the finite search in **GiftBound.lean**. All 248 audited declarations passed without **sorryAx**. Dependencies include **propext**, **Quot.sound**, **Classical.choice**, **Lean.ofReduceBool** and **Lean.trustCompiler**. Lean native evaluation trusts the compiler. The Python calculations supply no proof premises.

The other Markdown files preserve previous checkpoint reports. Their bounds and reproduction instructions refer to the versions they describe.
