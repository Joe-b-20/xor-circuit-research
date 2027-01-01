# Lower-bound proofs

Three computer-assisted lower bounds for one 32-bit AES forward MixColumns column (the 32×32
binary matrix over GF(2)), counting two-input XOR gates. The strongest unrestricted one, 76, is a
Lean 4 development checked by the Lean kernel; the other two are written proofs with finite checks.

| Proof | Statement | Model | Check (from repo root) | Time |
|---|---|---|---|---|
| [mixcolumns-lb76-lean](mixcolumns-lb76-lean/) | Every circuit has ≥ 76 gates (with an 88-gate circuit: 76 ≤ L ≤ 88), proved in Lean 4 (`MC.interval76`) | No depth or fan-out limit; cancellation allowed | `cd lower-bound-proofs/mixcolumns-lb76-lean/lean && sh verify.sh` (Lean 4.24.0, not run in CI) | about 1 h 10 min, 8 threads, 14 GB |
| [mixcolumns-lb75](mixcolumns-lb75/) | Every circuit has ≥ 75 gates (with an 88-gate circuit: 75 ≤ L ≤ 88) | No depth or fan-out limit; cancellation allowed | `python3 lower-bound-proofs/mixcolumns-lb75/verify_all.py` | ~1.5 min |
| [mixcolumns-lb93-depth3](mixcolumns-lb93-depth3/) | Every circuit of depth ≤ 3 has ≥ 93 gates (with a 97-gate circuit: 93 ≤ D₃ ≤ 97) | Inputs at depth 0, outputs at depth ≤ 3; cancellation allowed | `python3 lower-bound-proofs/mixcolumns-lb93-depth3/verify_all.py` | 17–23 min |
| | quick check: hashes and first five finite stages, not a proof replay | | `python3 lower-bound-proofs/mixcolumns-lb93-depth3/verify_all.py --quick` | ~10 s |

[mixcolumns-lb75-open-cases](mixcolumns-lb75-open-cases/) is not a new bound. It is a partial result
inside the 75 proof's machinery at G = 75. Of the 1,508 oriented claims that the 75 proof's own rows
leave open there (an LP count), four batches of new rows, proved in written addenda and certified by
exact integer certificates, exclude 822, so 1,508 -> 1,313 -> 996 -> 789 -> 686. With the author's
October 2026 rows (push5/push6) added, 406 more are excluded by exact certificates and 280 remain open
(LP counts). Since 11 November 2026 the 5,908 claims that the 75 proof's own rows exclude at G = 75
also have exact certificates, so 7,136 of the 7,416 claims are excluded by certificates and the 280
others are identified by name. The 280 claims are still open, so **inside that framework the bound
stays 75**; the bound 76 itself is now established by the separate Lean proof in
[mixcolumns-lb76-lean](mixcolumns-lb76-lean/), and this folder remains as a record. Closing it on its
own terms would still need an independent review that the 75 proof's framework applies at G = 75 and
review of the new rows' proofs; see
[ACCOUNTING-G75.md](mixcolumns-lb75-open-cases/ACCOUNTING-G75.md). Check:
`python3 lower-bound-proofs/mixcolumns-lb75-open-cases/verify_all.py` (~90 s; certificate arithmetic,
coverage and the October rows' finite facts only, not the arguments).

The two Python checks need Python 3.10+ (standard library only); the depth-3 proof also needs `g++`
with C++17. Both are single-threaded. Do not run with `-O`. The Lean proof needs Lean 4.24.0 (via
`elan`), Lake, a C compiler, Python 3.10+ and GNU `sha256sum`; CI only checks its file hashes. None of
the proofs determines the optimum, and the 93 bound says nothing about depth > 3.

The two written proofs hold the full text (`PROOF.md`, `PROOF.pdf`), the checkers and data, and
their provenance (`PROVENANCE.md`); the Lean folder holds the project, its notes, the verification
records and its provenance. Licenses: `mixcolumns-lb75/LICENSE` (MIT); the depth-3 package
has no license file of its own, only `supplement/LICENSE` (MIT) for its four added modules.

The depth-3 full check took 22.5 min from a fresh copy on 2026-10-29 (16 min 39 s in the
2026-10-23 audit). The proofs were developed with language-model assistance and have not had
human peer review; the checks replay the finite computations, not the mathematical reductions.
