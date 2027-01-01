# xor-circuit-research

[![checks](https://github.com/Joe-b-20/xor-circuit-research/actions/workflows/checks.yml/badge.svg)](https://github.com/Joe-b-20/xor-circuit-research/actions/workflows/checks.yml)
[![lower-bound proofs](https://github.com/Joe-b-20/xor-circuit-research/actions/workflows/proofs.yml/badge.svg)](https://github.com/Joe-b-20/xor-circuit-research/actions/workflows/proofs.yml)

Small, shallow circuits for parts of ciphers: XOR circuits for linear maps and Boolean circuits
with AND gates for the AES S-box and its inverse (also with a direction bit), the two searches
that found them (XORFlux and BoolFlux), how those searches came to be, and three lower-bound proofs
for AES MixColumns, one of them checked in Lean 4.

**205 XOR circuits for 61 linear maps, 77 Boolean circuits for the AES S-box, 48 for its inverse
and 31 for the S-box with a direction bit.** A circuit
is written **G@D**: G two-input gates, with every output at depth at most D (inputs are at depth
0). For the S-box, G counts every gate (AND, XOR, XNOR, NOT) and the number of AND gates and the
AND depth are given with it: NIST's four metrics. Fewer gates is better, and so is a lower depth;
a circuit at a lower depth also counts for every higher one.

## Selected results

Each of these has fewer gates than NIST's circuit for the same map, at the same or a lower depth
(for the S-box: with the same number of ANDs and the same AND depth, unless the row says
otherwise), or reaches a depth NIST's circuits do not, or (for the S-box) needs fewer ANDs at
the same gate depth. NIST's circuits are those of its
[circuit repository](https://github.com/usnistgov/Circuits) and
[list of circuits](https://csrc.nist.gov/projects/circuit-complexity/list-of-circuits).
The comparison is with NIST's circuits only, with one exception: gate depth 12 at AND depth 3
was already reached for the AES S-box by SLICE (Kim, Baek, Jeon, Hadžić and Kim,
[IACR ePrint 2026/726](https://eprint.iacr.org/2026/726), Listing 3), with 149 gates of which
42 are NANDs. Our 181@12 is not the first circuit there and has 32 more gates; it has 7 fewer
ANDs (35).

| Map | Ours | NIST |
|---|---|---|
| ARIA | **384@4** | 387@7 |
| Twofish | **107@8** | 111@8 |
| CLEFIA M1 | **99@9** | 103@10 |
| Grøstl | **347@10** | 410@12 |
| Whirlpool | **383@9** | 425@11 |
| Khazad | **338@15** | 366@18 |
| SKOP15 8×8 MDS over GF(2⁴) | **146@14** | 170@19 |
| JPST17 8×8 MDS over GF(2⁸), inverse | **493@11** | 528@11 |
| KLSW17 8×8 MDS over GF(2⁸) | **347@6**, **321@10** | 364@11 |
| KLSW17 4×4 MDS over GF(2⁸) | **64@6** | 72@7 |
| AES S-box, 28 ANDs, AND depth 4 | **174@14**, **132@20**, **131@21**, **129@25** | 176@14, 134@20, 132@22 |
| AES S-box, 32 ANDs, AND depth 4 | **114@19**, **111@25** | 117@19 |
| AES S-box, 32 ANDs, AND depth 5 | **108@19**, **105@24** | 108@20, 107@22 |
| AES S-box, 33 ANDs, AND depth 4 | **112@16**, **109@17**, **108@18** | 115@15, 107@20 |
| AES S-box, 35 ANDs, AND depth 3 | **165@13**, **160@14**, **153@15** | 183@13, 172@14, 157@15 |
| AES S-box, AND depth 3, gate depth 12 | 181@12 with **35 ANDs** | none (lowest gate depth at AND depth 3: 13); outside NIST's repository, [SLICE](https://eprint.iacr.org/2026/726) reports 149@12 with 42 ANDs |
| AES inverse S-box, 28 ANDs, AND depth 4 | **153@15**, **143@16**, **135@18**, **132@20** | 156@15, 150@16, 135@20 |
| AES inverse S-box, 32 ANDs, AND depth 4 | **122@16**, **119@18** | 123@15 |
| AES inverse S-box, 33 ANDs, AND depth 4 | **113@15**, **109@17** | 115@15, 114@18 |
| AES inverse S-box, 35 ANDs, AND depth 3 | **154@14**, **151@15**, **145@17**, **143@18** | 190@14, 157@15 |
| AES inverse S-box, AND depth 3, gate depth 13 | **163@13** with 35 ANDs | none (lowest gate depth at AND depth 3: 14) |
| AES inverse S-box, AND depth 4, gate depth 11 | 143@11 with **45 ANDs** | 136@11 with 46 ANDs |
| AES S-box with direction select, 36 ANDs, AND depth 6 | **206@20**, **180@22**, **175@23**, **171@25** | none below gate depth 26 (191@26, 187@27) |
| AES S-box with direction select, 40 ANDs, AND depth 6 | **168@20**, **160@23** | 191@20, 184@23 |
| AES S-box with direction select, 41 ANDs, AND depth 6 | **159@21**, **150@23** | 165@21, 151@24 |
| AES S-box with direction select, gate depth 19 | **218@19** with 39 ANDs | none (lowest gate depth: 20) |
| AES S-box with direction select, AND depth 5 | **205@20**, **189@23** with 43 ANDs | none (lowest AND depth: 6) |

For 46 of the 53 maps taken from NIST's repository, we have a circuit with fewer gates than
NIST's at the same or a lower depth; on the other maps NIST is ahead at some depths. For AES
MixColumns and InvMixColumns we no longer have one: NIST's circuits of 2026-11-19 and 11-20 equal
our MixColumns 89@4 (our 97@3 and 88@5 already equalled NIST's) and, for InvMixColumns, have fewer
gates than ours at depths 5 to 7, 10 and 11 (117@5, 103@6, 98@7, 92@10, 91@11; ours 118@5, 104@6,
101@7, 93@10, 92@11) and reach 89 and 88 gates at lower depths (89@14, 88@16; ours 89@15, 88@17);
at depths 8, 9 and 12 the two are equal. Depth 5 is the lowest depth possible for InvMixColumns,
whose heaviest row has 19 ones. Against NIST's 135 forward AES S-box circuits, 67 of our
77 S-box circuits are new points (no NIST circuit is as good in all four metrics); NIST's circuits
of 2026-11-18 to 11-25 equal 2 of the other 10 and beat 8, which are kept for
[hardware/](hardware/README.md) and marked in the list. 18 of NIST's 41 Pareto points are dominated by one of ours
(as good in all four metrics and better in at least one); at the other 23 we have only circuits
equal to NIST's or none better. Against NIST's 114 inverse S-box circuits, 41 of our 48
inverse circuits are new points (NIST's newer circuits beat the other 7, kept and marked in the
same way), and 15 of NIST's 37 inverse Pareto points are dominated by one of
ours; they come from the runs of 2026-11-16 and 11-17, published with their logs. Against NIST's 9
circuits for the S-box with a direction bit, each of our 31 is a new point and 8 of NIST's 9 Pareto
points are dominated by one of ours; they are built from our forward circuits.
None of ours has fewer than 28 ANDs (NIST's open target is 27) or fewer than 103 gates (we have
103 at gate depth 29, NIST at 32), and all of them descend from NIST's circuits. We don't claim any circuit
is optimal or the best known. The complete comparison, map by map and depth by depth, is in
[circuits/](circuits/README.md#circuits) (the S-box and its inverse in their own sections: [S-box](circuits/README.md#aes-s-box), [inverse](circuits/README.md#aes-inverse-s-box), [with direction select](circuits/README.md#aes-s-box-with-direction-select)); the time and hardware behind each linear-map circuit
are in [circuits/SEARCH-TIME.md](circuits/SEARCH-TIME.md).

The 56 circuits that XORFlux v9 found on 2026-12-13, for 24 maps, are improvements of someone
else's circuits, not results from scratch. Every one of them was found by a search that started
from a circuit of [crypto-circuit-records](https://github.com/jeckside/crypto-circuit-records)
(Eugene Volokitin, MIT license; releases v1.0.0 and v2.0.0) or from a circuit of ours that
descends from one; each circuit's header and logs name the circuit it started from, and the start
circuits are kept in [search/linear/external/](search/linear/external/crypto-circuit-records/).
Several of that repository's v2.0.0 circuits had themselves been found with this repository's
XORFlux v8, as its README states. The maps aes-mc-invmc-combined and kuznyechik-l-step are from it
too. Credit and terms are in [NOTICE](NOTICE).

## Contents

| Section | What is in it |
|---|---|
| [circuits/](circuits/README.md) | the smallest circuit our searches found at each depth, per linear map, and our AES S-box and inverse S-box circuits (also with a direction bit), in NIST's file format, each with its logs, next to NIST's circuits; one independent checker for all of them |
| [search/](search/README.md) | the two searches: [XORFlux](search/linear/README.md) for XOR circuits of linear maps and [BoolFlux](search/nonlinear/README.md) for Boolean circuits with AND gates, each with how it works, how to use it and how it came to be |
| [hardware/](hardware/README.md) | standard-cell benchmarks of our AES circuits against NIST's: area, delay and power after synthesis, placement and routing (Yosys, ABC, OpenROAD; Nangate45 and SKY130), with every netlist checked equivalent; and [a study](hardware/research/README.md) of what the gate counts miss physically, on 1,457 circuits mostly from all our search runs, with recommendations for searching for better hardware directly |
| [lower-bound-proofs/](lower-bound-proofs/README.md) | three proofs: AES MixColumns needs at least 76 XOR gates (a Lean 4 development, kernel-checked), at least 75 (a written proof with exact certificates), and at least 93 at depth 3; and the certified open cases of the 75 proof at G = 75 (no new bound) |

**Proof status:** the lower-bound proofs were developed with language-model assistance and
have not been peer reviewed. For the 75 and depth-3 proofs the checkers replay the finite
computations, not the mathematical arguments, so a passing check is not a certification of the
proofs. The 76 proof is different: every step is checked by the Lean 4 kernel (trusted base: Lean's
standard axioms plus compiler trust for `native_decide`), with no human review of its notes. The folder
[mixcolumns-lb75-open-cases](lower-bound-proofs/mixcolumns-lb75-open-cases/) records certified partial
progress inside the 75 proof at G = 75 (open claims 1,508 -> 686 with the November rows, 280 with the
October rows added); it raises no bound.

**Update (1 January 2027):** the unrestricted bound is now 76 ≤ L ≤ 88, by the Lean 4 proof in
[mixcolumns-lb76-lean](lower-bound-proofs/mixcolumns-lb76-lean/) (`MC.interval76`), a separate argument
from the 75 note. Sizes 77 through 87 remain open; nothing says 88 is optimal.

**Research status as of 11 November 2026:** the proved bounds were: AES MixColumns needs
at least 75 XOR gates (75 ≤ L ≤ 88) and at least 93 at depth 3 (93 ≤ D₃ ≤ 97). The work toward 76
inside the 75 framework was incomplete. At G = 75, 7,136 of the 7,416 oriented claims are excluded by exact certificates and 280
are open. The exclusions also assume that the 75 proof's framework applies at G = 75, which has not
been reviewed independently, and they rest on new rows whose proofs have had language-model review
only. [ACCOUNTING-G75.md](lower-bound-proofs/mixcolumns-lb75-open-cases/ACCOUNTING-G75.md) lists these
obligations. Work in progress, including experimental search-engine changes that are not on `main`, is
on the branch [`phase-2026-11-09`](https://github.com/Joe-b-20/xor-circuit-research/tree/phase-2026-11-09/research/phase-2026-11-09)
(`research/phase-2026-11-09/CHECKPOINT.md`); the sprint of 7-8 November is kept as the tag
`sprint-2026-11-07-final`.

Maps (61): AES MixColumns and InvMixColumns, the two combined in one map, the AES S-box bottom
linear layer, FOX MU4 and MU8, the function l of Kuznyechik, and every linear map of NIST's
[circuit repository](https://github.com/usnistgov/Circuits/tree/master/data/slp/2021-linearmaps)
(ARIA, Twofish, Grøstl, CLEFIA, Khazad, Whirlpool, Joltik, Skinny, PRINCE, QARMA and 37 MDS
matrices from the literature). S-box circuits are compared with every forward AES S-box circuit
of NIST's repository at commit
[12030e3](https://github.com/usnistgov/Circuits/tree/12030e3187853d670158608d986568416b425307/data/slp/aes)
(135 circuits), inverse S-box circuits with its 114 inverse ones and the ones with a direction bit
with its 9, all kept verbatim in
[search/nonlinear/seeds/](search/nonlinear/seeds/).

## Checks

Every push runs, on GitHub ([checks](.github/workflows/checks.yml)), the independent circuit
checker, which checks every linear-map circuit against its matrix and every S-box circuit (ours
and NIST's) by truth table, with the standard library only and none of the search code
(`python3 circuits/check.py`), and the XORFlux and BoolFlux test suites. The lower-bound
checkers run separately ([proofs](.github/workflows/proofs.yml)): the quick checks on every
change to `lower-bound-proofs/`, the full depth-3 replay (12 minutes on GitHub's runners)
monthly and on request.

## License

[Apache License 2.0](LICENSE), except where a folder has its own license file:
`lower-bound-proofs/mixcolumns-lb75/`, `lower-bound-proofs/mixcolumns-lb93-depth3/supplement/`,
`search/linear/versions/v1-mixcolumns-pipeline/` and the v2–v4 framework versions are MIT. Data
from NIST's circuit repository and circuits from published work keep their own terms; see
[NOTICE](NOTICE).
