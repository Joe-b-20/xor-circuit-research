# AES MixColumns · Three remaining profiles on clean routes

**The unrestricted minimum is still between 76 and 88 two-input XOR gates.** The 88-gate construction is verified. This checkpoint proves two stronger counts for every circuit and reduces one family of possible 76-gate circuits to three numerical profiles.

For any correct program, the visible-gate bound rises from 45 to **46**, and the sum of visible gates and relevant quiet auxiliaries rises from 47 to **49**. At physical size 76, if routes 5, 6 and 7 are clean, that sum must equal **50**. The repeated-root, entry and auxiliary counts must sum to **17**. No gate can be paid to the initial stage on stripe 4.

The restriction on routes matters. In particular, the three profiles below cover the affected-block set {0,2,3} at every routed cost. Other affected-block sets can fall outside this argument. The profiles describe necessary conditions. None is known here to have a 76-gate realization.

## Reading the certificate

Start with **ShiftCertificate.lean** and **checks/Use.lean**. Names in this report are relative to **MC.Cut.Strip.Fold.Triad**. The unrestricted model is **MC.Computes** in **Model.lean**. A wire is a 32-bit coefficient vector over GF(2). A gate XORs two available wires. All 32 output rows must be available. Depth, cancellation, reuse of output values, fan-out and repeated values are unrestricted. The coefficient convention is little-endian within each byte, with AES reduction byte 0x1b.

Stripe j consists of the four input positions j, j+8, j+16 and j+24. A wire's key is its restriction to stripes 0, 3 and 7. It is visible if this key is nonzero, and active if its restriction to 0 and 3 is nonzero. A quiet wire has key zero.

| Symbol | Exact count |
|---|---|
| V | Gates with a visible result |
| I | Visible gates with a quiet operand, called entries |
| C | Remaining visible gates, called charged gates. Thus V = I + C |
| A | Quiet gates touching stripe 1 or 2, excluding the four stripe-2 output values |
| E | Entries whose quiet operand touches stripe 1, 2 or 4 |
| R | Number of roots minus number of distinct root keys. Roots consist of the visible inputs and the charged gate results |
| D | Number of distinct root pairs (key, restriction to stripes 1, 2 and 4) minus the number of distinct root keys |

The sets counted by V and A are disjoint. Other columns overlap. All bounds on parts of the program are separate from the physical lower bound of 76.

## The 76-gate endpoint

**Core.profiles76** applies to the submitted program under **Physical.Clean F [5,6,7]**. **Core.profiles023** proves the same result from the affected-block list [0,2,3]. In either case every active wire has even parity on stripe 7. The exact list order in **Exterior.profile7** is the column order below.

| R | D | I | E | A | C | V |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 15 | 12 | 1 | 34 | 49 |
| 1 | 1 | 16 | 13 | 0 | 34 | 50 |
| 2 | 2 | 15 | 12 | 0 | 35 | 50 |

For the third row **Exterior.doublePosition** also holds. Some single key carries two distinct odd stripe-2 values. Among the eight input positions on stripes 1 and 2, every position that does not enter at that key has its four-output incidence vector in a common subspace spanned by two vectors. The eight vectors are distinct and nonzero, so at least five of the eight inputs enter at this key. **Exterior.twoOddPlane**, **planeSizes** and **planeEntry** give the details.

A route tracks ancestors of the four outputs on a stripe, including the sharing and initial-stage conventions of **RouteCore.lean**. Cleanliness excludes a nonstage charge in a selected block whose value lies outside the prescribed window of its route. The formal definitions are in **Physical.lean**, **LensLocal.lean** and **LensCore.lean**. The windows for 5, 6 and 7 use each stripe and its predecessor. **ForestPaths.md** explains the routing conventions.

## What the proof rules out

| Lean statement | Scope and consequence |
|---|---|
| **Core.unrestrictedProjection** | Every submitted program satisfies C ≥ 32 + R, V ≥ 46 + R and V + A ≥ 49. If every active wire has even stripe-7 parity, V + A ≥ 50. |
| **Exterior.cleanSevenPrice** | A fresh implementation with just route 7 clean satisfies C ≥ 33 + R, V ≥ 47 + R and V + A ≥ 50. **Core.sevenAt76** removes the freshness premise at size at most 76. |
| **Exterior.widePrice** and **wideEven** | For a fresh program, D = 1, A = 0 and either I = 15 or E = 12 imply C ≥ 35. Even stripe-7 parity on active wires raises this to 36. No upper bound on R is needed. |
| **Core.physical77** | With 5, 6 and 7 clean, violating any of the endpoint requirements in the theorem proves at least 77 physical gates. |
| **Exterior.tightFocused77** | With these routes clean, size at most 77, freshness and R + I + A ≤ 16 force size 77, I = 15, C = 36 and V = 51. |
| **Core.shiftCertificate** | Any implementation with at most 87 gates yields one no larger satisfying **Core.ShiftObstruction**, which retains the earlier constraints. |
| **Core.optimalIffNoShift** | Optimality at 88 is equivalent to the nonexistence of that obstruction. This last nonexistence claim is open. |

Freshness excludes redundant gate results. An unrestricted implementation has a correct fresh sublist. When a program has size at most 76, the established physical lower bound proves minimality, so freshness follows for that program itself. Theorems about the submitted list state **Computes** directly.

## Why the new counts hold

### 1. Count the interior of the visible projection

Project to stripes 0, 3 and 7. The previous argument required 16 active terminals, ten projected helpers and four high-only results. With exactly ten helpers the high-only count rises to seven. The critical leftover combination was eleven helpers and four high-only results.

The proof compares projections obtained by adding a linear function of a low stripe to stripe 7. If such a change removes a pure helper from one side, the dimension of the mixed low projections limits the number of removals on the other side. Grouping mixed values by their two low nibbles also bounds how many odd high differences the repeated groups can realize. The two bounds exclude the critical combination. **TwoGap.Shear.highTradeoff** in **Visible46.lean** proves that four high-only results force at least twelve helpers. **Exterior.charge32** and **overCost32** then give C ≥ 32 + R, counting repetitions separately. The entry rank is at least fourteen.

### 2. Force the outputs and the input labels to meet at one key

For R + I + A ≤ 16, earlier results force R = D = 1, I = 15 and A = 0. All four stripe-2 rows arise by cancellation between visible parents of equal key. One key K can have a nonzero root difference on stripes 1 and 2. Each of the eight input coordinates on those stripes enters exactly once as its own unit label.

Among any three distinct exits, at least one must use roots that can disagree. The three-path incidence argument is **Exterior.threeDisagreeIf**. Consequently at least two distinct rows exit at K. Suppose a row exits elsewhere. On its support the unique labels have already been assigned to that other key. Every K row must therefore agree there with either zero or the same root difference. But restricting the four AES rows to the support of any one of them gives four distinct nonzero values. This contradicts the two K rows. See **RowSupport.lean**.

A backward trace of the four rows then forces all eight units to enter at K. The proof also works with E = 12 in place of I = 15. The off-key entries are allowed to carry information on other stripes.

### 3. Change the projection and count the gates that disappear

A read of K occurs when a charged gate uses a K wire or a visible target already lies at K. For a linear Boolean function c of the eight distinguished input coordinates, translate a wire's key by K whenever c evaluates to one.

A translated K wire is either zero or K. All K variants therefore cost at most one introduction of K, with no gate needed for an input key. A charged gate whose K operand becomes zero can be skipped. A displaced output costs at most one XOR to restore. **KeyShift.lean** constructs the projected gate list in order. **RestoreKey.lean** reattaches output coordinates and selects a valid implementation. The count includes outputs at K and avoids double charging.

The crucial inequality in **Exterior.savingsDirect** is

$$
\#\{\text{K reads with }c=1\} \;\ge\;
\#\{\text{visible targets with }c=1\}+2
$$

for at least one such function. To see the constraint, the first stripe has four triple targets. A K wire must miss at least one of their four nibble values. Two root values and four unit steps permit at most six values. Zero and the first singleton already use two, and a triple produced by a unit step needs an even nonzero predecessor. This is **missingEffective**.

If no read has odd stripe-2 parity, seven independent directions must pass through even results of the eight unit steps. One odd value cannot supply the four different stripe-2 triples. If there is exactly one odd read, compare each dual coordinate of a stripe-1 triple with the same coordinate XOR stripe-2 parity. Failure to save two would force all four missing-or-present triples to occur. Two or more odd reads already give the saving using parity itself.

The two saved gates plus the repeated root give three in total. The transformed program still needs 32 interior gates. Thus C ≥ 35 in this case. Otherwise R + I + A ≥ 17 already implies V + A ≥ 49.

### 4. Exclude the fourth numerical profile

The intermediate result **Exterior.fourProfiles** includes a fourth tuple (3,1,15,12,0,35,50). That branch requires 35 distinct active keys. With 35 charged gates and 12 visible inputs, three repeated keys leave only 44 distinct keys in total. At most nine can be inactive.

On a clean route 7, four stripe-7 input singletons and four required triples already give eight distinct inactive keys. At least two distinct nonzero even nibbles are also needed. With one available weight-two mask, the set consisting of zero, the mask, the units and their translates cannot supply all four triples. If the only available even nonzero mask is 1111, it cannot be the first new even mask made from units. **Exterior.highTrace**, **highPair** and **tenHigh** formalize this argument. Ten inactive keys contradict the allowance of nine. **Exterior.threeProfiles** gives the surviving table.

## Separate computational check

The archive includes two independent Python enumerators for a finite model. It has two rooted trees with one edge per input unit, a second root displacement supported on the first tree's labels, and four required output differences. **checks/prufer_check.py** enumerates labeled trees via Prüfer words. **checks/path_check.py** instead builds four paths by extending their intersections, using the three crossing signatures 5, 10 and 15. They match on the complete canonical set of 1,180 records.

| Maximum gain over the 256 linear tests, using all eight unit-step results as reads | Forests |
|---:|---:|
| 4 | 64 |
| 5 | 344 |
| 6 | 772 |

The minimum in this experiment is four. The Lean saving used above is two. Transferring the larger value requires a proof connecting the enumerated vertices to actual charged reads, including the chronology of the repeated root. No theorem here assumes that transfer or depends on the Python checks.

## Reproduction

Use Lean 4.24.0 with Lake, Python 3.11 or later, a POSIX shell and GNU sha256sum. In the extracted directory run

    sh verify.sh

The archive includes 1,475 Lean modules, 76 added here. The supplied log records an incremental build of **ShiftCertificate**. The audit covers 463 distinct declarations. Its log was computed in independent batches with the same import and the results concatenated in declaration order. The verification script also supports a single sequential audit. The supplied checks found no dependency on **sorryAx**. The project uses native evaluation and trusts the Lean compiler for those computations. The audit reports **propext**, **Classical.choice**, **Quot.sound**, **Lean.ofReduceBool** and **Lean.trustCompiler**.

The other reports describe earlier checkpoints. Their individual module counts and bounds reflect those earlier versions.
