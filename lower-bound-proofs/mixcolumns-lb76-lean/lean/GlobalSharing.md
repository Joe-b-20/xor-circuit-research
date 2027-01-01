# AES MixColumns and the cost of sharing

**The Lean-checked interval is still 76 ≤ L ≤ 88 physical binary XOR gates.** The project verifies an 88-gate circuit at depth five. The unrestricted lower bound excludes every circuit of size at most 75. No construction below 88 or proof that 88 is optimal is claimed.

This checkpoint adds a test for when a shared signal can help either side of a circuit, rules out the entire 94-charge case through 77 gates, and reduces the 76-gate, 95-charge boundary from eleven possible triples to eight. The new tests apply to arbitrary intermediate values and unrestricted cancellation.

## What a hypothetical 87-gate improvement would need

Start with any circuit of size at most 87. Among shortest implementations, choose one that minimizes the sum of the six blocks’ nonstage ancestor counts. Lean proves this choice exists. Write F for that circuit and g for its length. The proof never assumes that F follows the known 88-gate schedule.

* If an affected block consists of just one bit position, it must share at least **three distinct nonstage gates** with other blocks. If the block branches, it must share at least **four**. These counts apply separately to each such block. The same physical gate may contribute to more than one count.
* Split the six blocks into two groups. If they share at most one nonstage gate, every nonstage signal that feeds either group uses only input stripes needed by that group. A sole shared gate must fit inside the intersection of the two groups’ input windows.
* If g is 87 and the cheapest separate computation with this stage costs 88, all blocks participating in interblock sharing belong to one connected component. An isolated block with no interblock sharing is allowed. The extra hypothesis on the separate cost matters.

The first two tests hold for the selected minimum even when its separate cost exceeds 88. The third is a corollary of a general comparison with that cost. None of these tests assumes a designated set of helper masks.

## Physical gates and routed charges

An input is a unit vector over GF(2). A gate XORs any two available 32-bit coefficient masks. The outputs are the 32 rows of forward AES MixColumns, with little-endian bits in each byte and reduction constant 0x1b. The model allows arbitrary depth and fan-out, repeated values, equal operands, output reuse and cancellation. Lean chooses a shortest fresh circuit internally.

A stripe collects the four input bits at a fixed bit position across the bytes. The stage starts with the 32 inputs. A gate joins the stage if its parents already belong to the stage and its value is supported on at most one stripe. The replay charges the stage once, then accounts for the eight output positions. Positions 1 and 4 can use eligible earlier work from 0 and 3 respectively, giving six blocks.

| Block | Output positions | Input stripes in the selected outputs |
|---|---|---|
| 0 | 0, 1 | 0, 1, 7 |
| 2 | 2 | 1, 2 |
| 3 | 3, 4 | 2, 3, 4, 7 |
| 5 | 5 | 4, 5 |
| 6 | 6 | 5, 6 |
| 7 | 7 | 6, 7 |

A block is affected when a charged nonstage result changes under restriction to its assigned position’s local window. Branching means the single-channel property fails or there is a fork. The definitions are in `LensLocal.lean` and `TrailPressure.lean`. The windows in the table are the unions for whole blocks.

Write C for routed charges, R for charges beyond the first on a physical gate, and U for uncharged gates. Then g + R = C + U. The selected minimum has U = 0. Write T for the minimum cost of a valid bundle of separate programs with this stage, and d(r) for the largest saving on block r against the replay. The existing regional minimum theorem attains all these savings simultaneously.

    C = T + Σ d(r)        T ≥ 88

The unresolved issue is the difference between T and g. Reusing a physical result in multiple programs can make g smaller than T.

## Why a single shared gate is so constrained

Choose any subset B of the six blocks. Keep the stage and every gate needed by an unselected output. Trace actual operand paths, including paths whose contributions later cancel. The gates left over are the exclusive part for B. Its initial pool contains zero, the inputs and all kept results.

1. **Distinct new values.** For every shortest circuit, a replacement for B from that pool needs at least as many distinct new masks as there are exclusive gates. Equality is attained by the exclusive part itself. Any cheaper replacement gives a shorter implementation by dropping duplicate or already available results. This holds even for joint replacements. The clauses in `MixedViews.lean` allow different linear transformations for different blocks and deduplicate the combined result.
2. **A source cannot be independent.** A cut input is a kept value actually read by an exclusive gate. Pick such an input x. If x lies outside the span of all the other cut inputs and all selected targets, replace x by zero inside the exclusive part. Each signal there is in the span or its translate by x. Erasing the x component respects XOR on those gates and fixes all targets. At least the first gate reading x disappears. This contradicts minimality. `Core.sourceSpan` formalizes this argument without assuming the cut inputs are independent.
3. **One shared gate.** If there is only one shared nonstage gate, both its parents must be stage values. A nonstage parent would also reach both sides. Project onto whole stripes covering the selected targets. Every stage input projects to itself or zero. The shared gate projects to itself, one parent or zero. All these images are free. By minimality, no active source can vanish, so each active stage source is inside the window. A lone shared source outside the window would violate the span test. Thus the whole exclusive computation lies in the window. Tracing back from the outputs gives the same conclusion for every nonstage ancestor. Apply this on both sides.

The proof of the span test is in `PortRigidity.lean` and `SourceSpan.lean`. The remaining argument is in `SharedSource.lean`, `BridgeLocal.lean` and `OneCone.lean`.

## Paying for repeats across every split

For a group B let H(B) be the sum, over all physical gates, of the number of routed uses in B beyond the first. Let X(B) count distinct nonstage gates reaching both B and its complement, and write d(B) for the sum of the local savings there. For the selected minimum, Lean proves

    R = H(B) + H(complement B) + X(B)
    d(B) + 1[X(B) > 0] ≤ H(B) + X(B).

Here the indicator is 1 if the cut has a shared gate and 0 otherwise. A separate family of programs for B starting from the stage must pay strictly more in raw total length than the exclusive part whenever a block of B participates in interblock sharing. Equality would yield a shortest implementation with smaller total ancestor count. This strict comparison uses the sum of separate program lengths. The distinct-value comparison for joint replacements allows equality.

For a single-position block, H is zero. The locality theorem forces sharing when it is affected. Each such block can save at least two charges, or three if branching. Thus X is at least three or four respectively. The stronger result is X ≥ n + 1 for every achievable saving n on that affected block.

For any split with sharing participants on both sides, `Core.twoSides` gives g + 2 ≤ T + X(B). At T = g + 1 there must be a crossing. If there is exactly one, both sides have H = d. These are the connectivity and equality results in `OneGain.lean`.

There is also a concentration result. Let A be the number of affected blocks. For an integer k ≥ 0 with g + kA ≤ T, choose a smallest group B containing affected blocks and satisfying H(B) ≥ d(B) + k times the number of affected blocks in B. Such a group exists. Every split of B with affected blocks on both sides has at least two distinct gates reaching both parts. Removing any affected r from B reduces H by at least d(r) + k, plus one if B contains another affected block. Both estimates increase by the surplus over the threshold. See `Core.lightRule`, `Core.twoShared` and `Core.contribution`.

At 76 gates and C = 95, k = 4 is valid. Each affected block in the selected group contributes at least six or seven repeat charges according to branch status, rising to seven or eight with another affected block in the group. These contributions count charges. They can overlap.

## Boundary cases

| Physical size and charges of a fresh representative | Necessary conditions |
|---|---|
| At most 77 gates | C ≥ 95 and R ≥ 18 + U |
| 76 gates | C ≥ 95 and R ≥ 19 + U |
| At most 77 gates, C = 95 | Exactly three affected blocks. Either one branches and T = 88, or none branches and the size is 77 with T = 89. |
| 76 gates, C = 95 | One branching block, T = 88, and one of the eight triples below. A foreign operand lies on stripe 7 or the foreign operands span exactly four dimensions. |

The eight triples in the one-branch case are

    {0,2,3}  {0,3,5}  {0,3,6}  {0,3,7}
    {0,5,6}  {0,5,7}  {0,6,7}  {3,6,7}

The new arguments remove {0,2,7}, {2,3,5} and {3,5,6} from the earlier list of eleven at 76 gates and 95 charges. The result for {2,3,5} applies even without saturation. The list gives necessary conditions only. Cases with C ≥ 96 remain outside this enumeration.

The 94-charge case through 77 gates previously forced three affected blocks, no branching and T = 88. At cost 88, the stage supplies a useful non-input helper on **both** stripes 1 and 2. In the critical projection, two requested values together need at most four extra gates. A surviving helper makes even the full-stripe value affordable, and the full-stripe request is impossible on a collapsed stripe. This saves the one gate needed to rule out the case. See `PriceFour.lean`, `High95.lean` and `Eight.lean`.

At T = 88 there are at least 13 retained stage gates. With exactly 13, Lean forces the following payment profile in position order. This specifies counts, leaving the actual masks undetermined.

| Position | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Stage payments | 0 | 1 | 1 | 0 | 2 | 3 | 3 | 3 |
| Local program lengths | 10 | 10 | 10 | 14 | 9 | 8 | 7 | 7 |

## Controls and an example

The computational checks exercise the lemmas on concrete circuits. They do not exhaust the space of possible circuits.

* `checks/sharing.py` rebuilds 576 schedules across three circuits, 64 block selections and three projection choices. No tested projection shortened the 88- or 91-gate examples. On the padded 93-gate example it found 48 shorter schedules, including 32 cases where reuse of mask values was needed to detect the improvement. The counts are selection and mode pairs.
* `checks/bridges.py` tests 6,056 active source and selection pairs for span and 4,496 eligible pairs for support. It reconstructs every shortening flagged by the span test and checks all 32 outputs.

| Circuit | Selections with one shared gate | Span flags | Support flags |
|---|---:|---:|---:|
| 88-gate witness | 0 | 0 | 0 |
| 91-gate modified witness | 0 | 0 | 0 |
| 93-gate padded witness | 0 | 16 | 8 |
| 90-gate single shared gate example | 32 | 12 | 12 |

For the 90-gate example, take wire 52 of the witness, the mask 0x06000204 used in block 2. Replace one XOR of a and b in block 5 by (a XOR 52) XOR (b XOR 52), where 52 denotes the wire. The extra signal cancels. Selecting block 5 exposes the violation because that block needs only stripes 4 and 5. All twelve flagged selections return to 88 gates. A clean test result is insufficient to certify optimality, as the 91-gate control illustrates.

## Reproduction and trust

The archive contains 1,072 Lean modules, the explicit witness, four Python checks with expected data, and build and axiom logs. Use Lean 4.24.0 with Lake, a POSIX shell, GNU sha256sum and Python 3.11 or newer. Extract the archive, enter its project directory and run

```sh
sh verify.sh
```

The script checks the manifest, builds `CompleteSharing`, runs the axiom audit and compares all four control calculations byte for byte. The included build log records an incremental Lake build. A cold build can take substantially longer. The audit checks 64 declarations for axiom dependencies and found no `sorryAx`. The 88-gate witness uses `propext` and `Quot.sound`. The lower-bound chain also uses `Classical.choice`, `Lean.ofReduceBool` and `Lean.trustCompiler` because it includes native computation.

Start with `Model.lean`, `Witness.lean`, `CompleteSharing.lean` and `checks/Audit.lean`. In namespace `MC.Cut.Strip.Fold.Triad.Core`, the main theorem `globalSharing` extracts the selected minimum from any alleged counterexample. The theorem `pairedSharing` adds a shortest forward and transpose pair with fan-out bounds. Its forward circuit and the minimum chosen by ancestor count have the same length and may differ. The proof keeps these two choices separate.

The theorem `optimalIffNoSharing` reduces unrestricted optimality to the nonexistence of a `SharingObstruction`. **That nonexistence remains unproved.** In particular the eight triples describe just one boundary and the connectivity result assumes a one-gate advantage over the separate cost. The file `Previous.md` preserves the previous checkpoint for comparison. Its 94-charge and eleven-triple lists are superseded here.
