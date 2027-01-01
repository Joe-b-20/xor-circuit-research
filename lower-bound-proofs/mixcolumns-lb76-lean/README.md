# AES MixColumns: an unrestricted 76-gate lower bound, checked in Lean 4

**Joe Bachir · Lean 4 project (Route98 edition, December 2026) · package of 1 January 2027**

Every two-input XOR circuit computing one 32-bit AES forward MixColumns column has at least 76
gates. Depth, fan-out, cancellation, zero results, repeated values and output reuse are
unrestricted; every gate counts. With the included 88-gate circuit, 76 ≤ L(M) ≤ 88. Neither end is
claimed tight, and nothing is said about sizes 77 through 87.

Unlike the other folders here, the whole argument is machine-checked by the Lean 4 kernel. The
statement, in [`lean/Lower76.lean`](lean/Lower76.lean):

```lean
theorem MC.interval76 :
    (∀ gs, Computes gs → 76 ≤ gs.length) ∧
    (∃ gs, Computes gs ∧ gs.length = 88)
```

`MC.Computes` ([`lean/Model.lean`](lean/Model.lean)) says that a list of gates, each the XOR of two
earlier wires, ends with every output row of the MixColumns matrix among its wires. There is no
freshness, minimality or depth hypothesis on the circuit. The matrix is built in Lean from the
GF(2^8) arithmetic of FIPS-197 (first row `[02 03 01 01]`, reduction byte `0x1b`, bit `i` of the
32 = bit `i mod 8` of byte `i div 8`, least-significant bit first), the same convention as the
circuits in this repository.

**Trusted base.** Lean 4.24.0 and its kernel; the standard axioms `propext`, `Quot.sound`,
`Classical.choice`; and `Lean.ofReduceBool` with `Lean.trustCompiler`, which is what `native_decide`
needs: finite checks (enumerations, tables) are evaluated by compiled code rather than by the
kernel. The audit in `lean/checks/Check.lean` walks every dependency of 275 theorem roots and fails
on any other axiom, on `sorryAx`, or on a missing declaration. No external Lean package is used
(`lake-manifest.json` lists none; there is no Mathlib).

## Read

- [`lean/README.md`](lean/README.md): the project's own README. Its newest result is a set of
  *necessary conditions* on any 76-gate circuit (`QuietRoutes.plans89`, `Core.endpoint76`); those do
  not raise the bound and are not claimed to.
- [`lean/Previous.md`](lean/Previous.md), [`lean/Proof.md`](lean/Proof.md),
  [`lean/Sharing.md`](lean/Sharing.md) and the other notes in `lean/`: the informal write-ups of the
  argument that the Lean files formalize.
- [VERIFICATION.md](VERIFICATION.md): what the checks do, the expected output and the machine records.
- [PROVENANCE.md](PROVENANCE.md): where the archive comes from, how it was checked, review status.

## Check

Lean 4.24.0 via `elan` (the pinned `lean/lean-toolchain` selects it), Lake, a C compiler, Python 3.10
or newer and GNU `sha256sum`. From the repository root:

```sh
cd lower-bound-proofs/mixcolumns-lb76-lean/lean
sh verify.sh
```

It checks the file hashes, builds the project (about 1,750 Lake jobs, 1,703 top-level modules),
runs the four Lean audits and about twenty Python recomputations compared byte for byte against the
shipped JSON, and ends with

```text
Verified 275 roots, 37997 declarations
Axiom union #[propext, Quot.sound, Classical.choice, Lean.ofReduceBool, Lean.trustCompiler]
Matched 1180 forests. Minimum gain 4 SHA256 97c7b2468a71d26275da3b006eb4afaa3c4c945d76f3426884fb89ab675012f7
Lean audit and independent checks passed.
```

Budget about 1 h 10 min with 8 threads and 14 GB of memory (see VERIFICATION.md for the records). The build
is not part of this repository's CI. For the main theorem alone:

```sh
lake build Lower76          # prints the axioms of MC.unrestricted76 and MC.interval76
lake build Endpoint76 && lake env lean --tstack=65536 checks/Check.lean
```

## How the proof is organised

`Lower75.lean` proves `MC.unrestricted75` (at least 75 gates) from counting arguments on the wires of
any program. `Lane.criterion76` (`FiveCases.lean`) shows that the bound 76 is equivalent to excluding
a specific finite family of pairs: a 75-gate program `F` together with a transposed companion `T`
(`Stable F T e a`, produced by `Lane.reduction` from any program of at most 87 gates), whose shape
is in the list `remaining75` and which satisfies the `FiveCases` and matching conditions.
`Dense.no75` (`NoBranch.lean`) excludes every such pair by the `eliminate` argument, applied to
whichever of `F` or `T` carries the branch. `Lower76.lean` assembles `MC.unrestricted76` and
`MC.interval76` with the 88-gate witness `MC.upper88` of `Witness.lean`. The tools are projections of every wire onto chosen input bit positions
("stripes"), exact minima for the projected computations (for example 34 gates for positions 0, 3
and 7: `Exterior.optimal34`, and 12 for any one output group: `MC.GiftTen.exactPrices`), and an
accounting of how much sharing between the projected and the remaining work is possible
(`Sharing.md`, `Previous.md`). The finite parts are decided by `native_decide` and `bv_decide`.

The argument is separate from the one in [`../mixcolumns-lb75`](../mixcolumns-lb75/) (parity masks,
transposition cycles and integer certificates). It therefore supersedes the "the bound stays 75"
status recorded in [`../mixcolumns-lb75-open-cases`](../mixcolumns-lb75-open-cases/), which is a
partial result inside the 75 proof's framework and remains as a record.

## Status

The Lean development was produced with large-language-model assistance under the author's
direction. Every step of the mathematics has been checked by the Lean kernel, which is the review
that matters for the theorem; the informal notes in `lean/*.md` have had no human peer review. A
later archive by the author (December 2026, "JointRank") adds further necessary conditions on
76-gate circuits with two explicitly external premises; it is not included here because it proves
no bound beyond 76.

License: the repository's [Apache License 2.0](../../LICENSE); the project ships no license file of
its own.
