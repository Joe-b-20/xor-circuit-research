# Why the three-stripe restriction costs exactly 34 XORs

Keep positions 0, 3 and 7 in each byte. A wire's projection is a triple \((a,b,h)\) of four-bit masks. Each field records which of the four input bytes contribute that bit. The 12 surviving inputs give 12 distinct unit masks. Of the 32 output masks, 20 stay nonzero and distinct.

| Wires | Nonzero projected masks |
|---|---:|
| Inputs | 12 |
| Outputs | 20 |
| Other masks forced by the proof | 14 |
| Total | 46 |

In a 34-gate restricted circuit the 14 other masks suffice. The concrete program in TwelveInput.lean reuses the same four high pairs on both sides. Each side then uses five additional helpers and produces its eight required outputs. Four high triples complete the 20 outputs. The cost is \(4+2(5+8)+4=34\).

## From an ordinary circuit to a counting problem

A gate is *visible* if its projected result is nonzero. An *entry* is visible and has a zero projected operand. It can only carry a projected mask already present. The remaining visible gates are *charged*. Use \(C\) for their number, \(I\) for entries and \(V=C+I\).

List the projected results of the charged gates together with the 12 nonzero input masks. Let \(R\) count repetitions after first occurrence in this list. The theorem `census` identifies the number of distinct nonzero projected masks on the whole circuit with \(12+C-R\).

Suppose \(C-R\le33\). The proof compacts the projection and fills in the other bits separately so the resulting program still computes the full AES map. This step allows arbitrary cancellation, repeated values, zero results and output reuse in the submitted program. The derived program has no repeated wire values and at most 33 charged gates. See ChargeShape.lean and Unique33.lean.

Call a wire *active* if its low pair \((a,b)\) is nonzero. A live gate is a charged gate with active result. The first part of the proof forces the following counts.

| Charged gate type | Count |
|---|---:|
| Inactive results, the four required high triples | 4 |
| Active output signatures | 16 |
| Other active results, called helpers | 13 |

The lower bound of 29 live gates is substantive. The theorem `Exterior.liveAt33` in KeyResult.lean proves it under the 33-charge assumption using the following earlier ingredients. A circuit with all active heights of even parity already costs 34. When an opposite-parity collision is present, a linear change in the high field removes at least one active value while keeping mixed low labels. At 27 or fewer live gates at most one helper can mix the two low stripes. Small rank and reachability checks then exclude the possibilities with fewer than 29 live gates. The last step counts the four high triples separately.

## Where the eight odd differences must go

At this point there are no nonzero inactive projected masks besides the four singleton inputs and four triple outputs. Each singleton must first enter an active wire. Each triple must be obtained from two active wires. Thus for every odd four-bit value \(u\) there is a pair of active masks with the same low pair and high XOR \(u\).

For each such difference the map
\[
(a,b,h)\longmapsto (a,b,h\oplus\operatorname{parity}(h)u)
\]
merges that pair. It fixes active targets and retains every low pair. The proof explicitly restores the required high-only and exterior rows. The relevant reductions are in Unique33.lean and AxisShear.lean.

Write \(p,q\) for the numbers of helpers confined to each pure axis. Let \(m=13-p-q\) count mixed helpers. Let \(U\) be the set of distinct mixed low pairs and \(u=|U|\). These quantities distinguish actual helpers from their low labels.

1. Both pure counts are at most five. A pure count of five would force all eight differences on that side, since each shear must reduce that side to at most four helpers. With 12 distinct anchor labels and only five additional masks, fitting eight opposite-parity pairs requires six masks over one anchor label. Thus all five helpers share one low label.
2. Even granting every possible height at that one label requires rank four in the mixed coordinates on that side. LabelCheck.lean verifies this against every three-dimensional subspace. The transfer argument would then force at least five helpers on the other side. That leaves only three mixed helpers, too few to span four dimensions. Consequently \(p,q\le4\).
3. At three or four pure helpers, a shear missing that side bounds its mixed rank above by \(6-p\). A collision on that side would permit a second choice of shear reducing the pure count while keeping the same span bound. The lower rank lemmas forbid this. Hence that side contributes no odd differences. With at most two pure helpers it contributes at most its helper count.

Set \(f(k)=k\) for \(k\le2\) and \(f(k)=0\) otherwise. Grouping mixed masks by low pair and counting opposite parities gives the necessary inequality

\[
  8\ \le\ f(p)+f(q)+\left\lfloor\frac{(m-u+1)^2}{4}\right\rfloor .
\]

Inside a class with \(a\) odd and \(b\) even masks there are \(ab\) opposite-parity pairs. The sum over classes is maximized by concentrating the extra masks. ConflictBudget.lean formalizes the bound.

## Why both sides cannot be supplied

Arrange \(U\) in a grid with \(d\) occupied row labels and \(e\) occupied column labels. The first side can receive a nonzero low label from a row or from the difference of two rows in a common column. Call the resulting set \(S\). Counting pairs by column and then by row labels gives

\[
 |S|\le d+\min\left\{\binom{u-e+1}{2},\binom d2\right\}.
\]

The other side has the same bound with \(d,e\) exchanged. The lower bounds on mixed rank imply \(d\ge\min(6-p,4)\) and \(e\ge\min(6-q,4)\).

The important dependency is time. A mixed signal cannot supply the pure side before its own independent low direction has been created. Chrono.lean tracks pure labels already available and the linear span of those that can be passed to mixed wires. An XOR relation involving three nonzero pure labels can introduce at most one new label. Let \(T\) cover such relations, let \(L\) be the set of pure low labels including zero, and let \(r\) be the mixed rank on this side. The induction yields

\[
  |L|+r\le 5+|S|+|T|.
\]

The five initial labels are zero and the four units. PureCount.lean bounds the possible pure relations when \(p\le2\). The resulting minimum contact counts are

| Pure helpers \(p\) | Minimum \(|S|\) |
|---:|---:|
| 0 | 12 |
| 1 | 11 |
| 2 | 8 |

The same requirements hold for \(q\) on the other side. PriceArithmetic.lean checks that no integers \(p,q,u,d,e\) satisfy all these inequalities. JointCells.lean applies that calculation to the two orientations of the **same** grid. This rules out \(C-R\le33\).

## What the result settles

The 14-dimensional space of required exterior contributions forces at least 14 entries, by GateFront.lean. Thus \(C-R\ge34\) and \(V-R\ge48\). Lift34.lean gives one full circuit attaining both equalities with \(R=0\).

For the separate 12-input problem, any solution with fewer than 34 gates could be combined with the complementary projection of the known full circuit. For each output, XOR the two parts. These extra gates cost zero in the charged count. The resulting full circuit would violate \(C-R\ge34\). TwelveInput.lean gives this reduction and checks the matching 34-gate implementation.

| Circuit | Physical gates | Depth | \(C-R\) | \(V-R\) |
|---|---:|---:|---:|---:|
| Restricted map only | 34 | 8 | 34 | 34 |
| Full map attaining both projection bounds | 103 | 11 | 34 | 48 |
| Full map with the smaller physical count | 88 | 5 | 36 | 51 |

The restricted row has a different input and output specification. The 14-entry requirement concerns full circuits only. The 103-gate witness precludes strengthening either full-circuit projection floor in isolation. Any stronger physical lower bound must also control other gates or prove a tradeoff with these projection counts.

