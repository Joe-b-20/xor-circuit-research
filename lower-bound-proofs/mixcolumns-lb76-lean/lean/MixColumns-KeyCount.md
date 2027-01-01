# AES MixColumns · A lower bound of 33 new projected values

**The unrestricted XOR optimum is still between 76 and 88 gates.** This checkpoint proves that every implementation must compute at least 33 distinct new values when we keep just three bit positions from each byte. The previous bound was 32. The proof also shows how much mixing is possible when the projected circuit has very little room.

The main file is `full/KeyResult.lean`. All statements below use two-input XORs, free wire reuse, arbitrary depth, and unrestricted cancellation. The lower bounds on the submitted list include repeated wire values and zero. The auxiliary arguments that require freshness explicitly use `Routes.Valid`.

## What changed

A stripe is the four bits at one position in the four input bytes. Keep stripes 0, 3 and 7 and replace all other input bits by zero. Write a wire's projected value as a triple \((a,b,h)\) of four-bit masks.

- A **visible** gate has a nonzero projected result. Write \(V\) for the number of these gates.
- A visible gate with a zero projected operand carries an earlier value across the projection. It is an **entry**. The other visible gates are **charged** and their count is \(C\).
- Form a list of the twelve visible inputs and the charged results. The number of occurrences after the first of each projected value is \(R\). Thus \(C-R\) counts the distinct new values.
- A **live** gate is charged and has \((a,b)\ne(0,0)\). A **helper** is live and falls outside the sixteen required active target signatures. A helper is **mixed** if both \(a\) and \(b\) are nonzero.
- Write \(A\) for the number of gates whose result is invisible, touches stripe 1 or 2 and is outside the four outputs of group 2. Lean calls this predicate `TwoHoles.aux2`.

| Quantity | Previous lower bound | New lower bound | Included 88-gate witness |
|---|---:|---:|---:|
| Distinct new projected values, \(C-R\) | 32 | **33** | 36 |
| Visible count after subtracting repeats, \(V-R\) | 46 | **47** | 51 |
| Visible gates plus selected invisible gates, \(V+A\) | 49 | **50** | 60 |

These counts overlap. Adding the three rows would count some gates several times. The earlier lower bound of 76 on the physical circuit survives unchanged.

The new bounds increase to **34, 48 and 51**, respectively, if *any one* of the following conditions holds. See `Exterior.priceStep`.

- The circuit has fewer than two distinct mixed low pairs \((a,b)\).
- Every active wire has even parity in \(h\).
- It has at most 12 projected helpers or at most 28 live gates.
- Some wire has \(a=b=0\) and a nonzero even-parity \(h\).
- Its root admits an auxiliary bundle of cost 88 under the existing routing definitions.

## Why 32 fails

The central idea is that sharing can require more distinct low pairs than a circuit can supply. The proof compares the needs of the two sides of the **same** circuit.

**1. Count equal low pairs.** Assume \(C-R\le 32\). The earlier counting lemmas leave exactly 28 live gates and four high-only gates in a compact projection. The four high-only results must be the four required triples on stripe 7. The only nonzero inactive values available are therefore the four singleton inputs and the four triples.

Each singleton must enter the active calculation. Each triple must be released by canceling equal low pairs. These events force all eight possible odd values of \(h_1\oplus h_2\) between two active wires with the same \((a,b)\).

In a group of wires with one fixed low pair, let \(e\) and \(o\) count distinct even and odd high values. There are \(eo\) opposite-parity pairs, and the group uses \(e+o-1\) repetitions of the low pair. With only four repetitions in total, the largest possible number of opposite-parity pairs is six. Eight different odd differences therefore need at least five repetitions.

There are at most 36 distinct active keys, including eight active inputs. Subtract five repetitions, then subtract the 24 different low pairs forced by the pure inputs and targets. At most **seven** distinct mixed low pairs remain.

**2. Remove one collision while keeping two mixed helpers.** For an odd high mask \(u\), use the linear map

\[
(a,b,h)\longmapsto (a,b,h\oplus \operatorname{parity}(h)u).
\]

Two high values differing by \(u\) now agree. The low pairs are unchanged, and active outputs have even high parity. The construction restores the other required values and compacts the resulting program. The eight possible choices let us remove a collision while retaining two distinct mixed keys. We have a valid circuit with at most 27 live gates, at least two mixed helpers and at most seven mixed low pairs.

**3. Show that the two sides demand more.** At 27 live gates there are at most eleven helpers. On either side let \(p\) count its pure auxiliary values and let \(r\) be the dimension of the span of its mixed low labels. With mixing present and \(p\ge2\), Lean proves \(p+r\ge6\). A projection using a basis of transfers from this side then forces at least five pure helpers on the other side. Repeating in reverse forces five here too. Two mixed helpers would bring the total to twelve, so each side can have at most one pure helper.

This last situation has a different obstruction. The four units and eight targets on each side need contacts with the mixed values. One pure helper can cover only a limited set of those contacts. Counting the remaining labels and the pairs that share a coordinate forces at least eight mixed low pairs. This contradicts the seven-pair limit in step 1. The formal conclusion is `Exterior.overCost33`.

## Why generation order matters

The mixed span calculation is sensitive to when a value becomes available. For two pure helpers on a side, a relaxed calculation grants every low label in a proposed three-dimensional subspace immediately. Across all 15 such subspaces, 20 choices of subspace and unordered helper pair pass that relaxation. **All 20 fail** once a low label must be introduced from previously constructed values. The separate Python check in `full/checks/key_sanity.py` reproduces this comparison over 25,878 helper pairs per subspace.

Lean proves a closure rule in `ReachSpace.lean`. It simultaneously bounds the available pure values and the subspace they can have supplied to mixed wires. `RankTwoFull.lean` and `ThreeMixedRank.lean` use this rule to exclude the small spans. The finite checks form part of the proof.

## What happens at 33

A second proof excludes the eight-pair escape at 27 live gates. It chooses the side with fewer distinct mixed labels and groups the pairs by their opposite coordinate. A group of four would leave all other groups as singletons. The first necessary XOR using a label rules that out. A group of three, even with all pair sums, leaves at least four labels uncovered. The remaining groups can supply at most three. Groups of size at most two supply too few contacts overall. This proves `TwoGap.oneMixedOnly` for fresh circuits.

At \(C-R=33\), one additional nonzero inactive even value would allow a high-coordinate change that reduces the active projection to at most 27 live gates. The preceding result forces all mixed wires to agree on their low pair. With that restriction and at most one nonzero even offset, each side requires six pure helpers. This exhausts the twelve available helper slots. The case with no mixed helper then requires at least fourteen by a separate finite check. Hence no such even value is possible.

Every submitted circuit attaining 33 must therefore satisfy all of the following.

- A compact representative has exactly **29 live gates**, including **13 helpers**, and **four high-only gates**. The original circuit has at least those live and helper counts.
- It uses between **two and eight distinct mixed low pairs**.
- For every odd high difference there is exactly one **unordered pair of projected active keys** with that difference and equal low coordinates. Repetition of a physical value does not create a new pair.
- Each of the eight odd changes above admits a compact transformed circuit with exactly 28 live gates and at least two mixed helpers.

The surviving mathematical question for this projection is whether all eight transformed circuits can arise from one common set of 37 active keys. The conditions are necessary. No construction attaining 33 is claimed.

## Consequences at physical size 76

The routing branch is independent of the three-stripe count. If a 76-gate circuit has clean routes 5 and 6, it must attain \(V+A=50\), branch at **both** blocks 2 and 7, and have no cost-88 auxiliary bundle. The three possible count profiles at this subtotal appear below. The entries are gates with exactly one invisible operand and a visible result.

| Repeated projected values | Entries | Selected invisible gates |
|---:|---:|---:|
| 1 | 15 | 1 |
| 1 | 16 | 0 |
| 2 | 15 | 0 |

If a 76-gate circuit does have a cost-88 auxiliary bundle, it must branch at block 2, have 4 in its boundary, and fit one of the eleven numerical profiles in `QuietDouble.lean`. These profiles cover only this bundle case. They do not enumerate all possible 76-gate circuits. The number 88 here measures the cost of an auxiliary bundle whose components may share physical gates.

## Verification and remaining target

Run `sh verify.sh` from the archive's `full` directory using Lean 4.24.0. The audit checks 89 theorem roots and visits 35,311 declarations. The allowed axioms are `propext`, `Quot.sound`, `Classical.choice`, `Lean.ofReduceBool` and `Lean.trustCompiler`. Finite checks use `native_decide`, so compiler trust is part of this result.

The 88-gate depth-five circuit remains the checked upper witness. The new theorem `Exterior.keyGoal` identifies the remaining proof obligation as the nonexistence of a circuit of at most 87 gates satisfying the accumulated necessary conditions. **That nonexistence has not been proved.**
