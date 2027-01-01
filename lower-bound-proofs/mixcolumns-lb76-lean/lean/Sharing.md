# Sharing between two exact MixColumns subproblems

**The unrestricted minimum for the full map remains between 76 and 88 XORs.** This note explains two exact subproblem optima, a physical gate bound with an explicit correction for sharing, and unconditional counts of gates touching specified inputs. See README.md for the full project’s stage and routing results.

## Two exact 34-gate problems

A stripe is one bit position across the four input bytes. The key of a wire is its restriction to stripes 0, 3 and 7. A wire with key zero is called quiet.

| Problem | Inputs that matter | Required outputs | Minimum two-input XOR gates |
|---|---:|---:|---:|
| Restrict every output to the three key stripes and discard zero rows | 12 | 20 | 34 |
| Compute the original output rows on stripes 2, 5 and 6 | 20 | 12 | 34 |

The second problem permits all 32 original inputs. Its output rows are precisely the rows that vanish under the restriction in the first problem. The first construction has depth eight. The second has depth five. Both lower bounds allow arbitrary depth, cancellation, fan-out, repeated values and reuse of earlier outputs.

The first proof is described in [Proof.md](Proof.md). For the second, QuietTranspose.lean converts a proposed circuit of length g to a transposed circuit with at most g − 8 gates. The transposed circuit must produce 20 masks. Projecting onto eight of its twelve coordinates requires at least 18 gates by the finite proof in BeltExact.lean. Eight other non-input outputs have zero projection, so their producers are disjoint from those 18 gates. Thus g − 8 ≥ 26. QuietWitness.lean gives a matching circuit.

## When can the two computations share work?

For a full circuit let V count gates with nonzero keys. A charged gate has nonzero keys on its result and both parents. An entry has a nonzero result key and one quiet parent. A root is a visible input or a charged result. R counts repeated root keys after the first occurrence. The three-stripe proof gives V ≥ 48 + R.

A cancellation here means a gate with a quiet result and two visible parents. Both parents have the same key. To measure the sharing available at these gates, inspect the circuit in execution order.

1. Mark an entry if a cancellation at its key occurs later.
2. Among those marked entries, count the ones with at least three earlier wires of that key. Call the count D. Inputs and repeated wire occurrences count.
3. Check whether a charged gate creates a new full mask at a key already present, and that key occurs at a later cancellation. The predicate `safe F []` says this never happens. If R = 0 the predicate holds automatically.

Lean proves the following whenever the check in step 3 passes.

\[
  g + D \ge 34 + V \ge 82 + R.
\]

For instance, at 76 gates the circuit needs D ≥ 6 + R or a collision of the kind in step 3. At 81 gates the corresponding requirement is D ≥ 1 + R or such a collision. With no cancellations the price is at least 82 + R at every depth.

The key step is to reconstruct a program for the twelve quiet outputs. For each relevant nonzero key choose a centre from its existing wires. Represent each wire of the key by its XOR with the centre. A cancellation needs one gate on the two representatives because the centre cancels. Each entry attaches another wire by a difference already present in the quiet program. For the first two attachments, one can move the centre to the attachment point for free. A later attachment needs at most one additional XOR. This gives a quiet program of length at most g − V + D. The proof respects gate order. It never borrows a future difference.

For arbitrary collisions, HybridChoice.lean supplies an unconditional reconstruction. It tracks individual wires when a single moving centre would fail. A fixed centre works on a cluster of roots if every difference from that centre is zero or an input. The proof preserves the ancestors needed by the other clusters. Every allowed reconstruction must still pay at least 34 gates. HybridShear.lean also permits substituting any free input or zero at each coordinate in the retained part. The numerical cost of the reconstruction depends on the submitted circuit.

| Full circuit | V | R | D | Quiet gates | Slack above 34 + V |
|---|---:|---:|---:|---:|---:|
| 88 gates at depth five | 51 | 0 | 0 | 37 | 3 |
| 103 gates attaining the projected minima | 48 | 0 | 0 | 55 | 21 |

Both have no cancellations at these keys. The 88-gate circuit has one late entry, but its key is never cancelled, so D is zero. This calculation exposes exactly why the new estimate alone cannot establish 88.

## A second unconditional count

Count a gate once if its result contains any bit from the indicated input stripes. The proof allows all other coordinates and all intermediate values.

| Input stripes | Minimum number forced |
|---|---:|
| 0, 1, 2 or 1, 2, 3 or 5, 6, 7 | 33 |
| 2, 3, 4 or 3, 4, 5 | 36 |
| 0, 1, 5 | 40 |
| 0, 1, 2, 3 or 1, 2, 3, 4 | 41 |
| 2, 3, 4, 5 | 44 |

For the last row, first charge 18 gates on stripes 2 and 3. The complementary parts of ten independent rows require ten more directions. Then expand the counted set to include stripe 4. Four distinct pairs first appear there, and the corresponding four triples on stripe 5 are independent. Adding stripe 5 repeats the argument with the triples on stripe 6. The sum is 18 + 10 + 8 + 8 = 44.

An intermediate result may disappear by cancellation on an earlier stripe and become useful later. Iterate.lean carries a basis of the surviving components from one step to the next. It charges only directions that vanish on the next mask. This prevents charging the same information twice.

## Relevant proofs in the full project

Use the verification instructions in README.md. The Python programs independently replay the two witnesses on 4,096 and 1,048,576 assignments respectively.

| Start here | Contents |
|---|---|
| Model.lean, Witness.lean | Original model and 88-gate full witness |
| TwelveInput.lean, ExactProjection.lean | First exact minimum, 46 distinct projected masks and 48 visible gates |
| QuietTranspose.lean, QuietMap.lean, QuietWitness.lean | Second exact minimum |
| Centres.lean, RootReplay.lean, ReplayCases.lean | Chronological sharing argument and both controls |
| HybridReplay.lean, HybridChoice.lean, HybridShear.lean | Unconditional reconstruction and allowable substitutions |
| ProjectionPairRank.lean, Fringe.lean, PeelMask.lean, Iterate.lean | Independent directions and transfer between groups of stripes |
| Triple36.lean, FourStripes.lean, SeparatedStripes.lean | Applications to the actual AES output masks |
| SharingResult.lean, checks/Check.lean | Combined result and exact list of audited declarations |
