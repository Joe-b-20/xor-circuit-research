# Lean certificates for XOR circuits

Kernel-checked proofs that a concrete XOR circuit (a straight-line program of two-input XOR
gates) computes a concrete GF(2) linear map, with exactly G gates and depth exactly D.  This is
the formal-verification component of XORFlux v9; it complements the two independent Python
checkers in [circuits/](../../../circuits/README.md) (`check.py`, `crosscheck.py`).  The
certificates are not checked on GitHub: Lean is not part of the repository's CI, and the
results below are from the runs named there.

```
XorCert/                    Lake package (Lean 4.36.0, core only, no dependencies)
  XorCert/Spec.lean         the statement: circuits, matrices, evaluation, depth, `Certified`
  XorCert/Check.lean        the checker that the kernel evaluates
  XorCert/Sound.lean        `check_sound`: an accepting checker run implies `Certified`
  XorCert/Complete.lean     `check_complete`: a certified circuit passes the checker
  XorCert/Parse.lean        parsers for the NIST circuit and matrix files, run in the kernel
  test/Axioms.lean          `#print axioms`, small examples, rejected claims
  certs/circuits/<map>/     generated certificates, one per circuit of circuits/
  certs/runs/<run>/         generated certificates for an engine run directory
  certs/negative/           mutated certificates (negative_tests.py)
gen_cert.py                 writes one certificate (a thin translator, not trusted)
certify.py                  batch driver: circuits/ or a run directory -> results/*.json, *.md
negative_tests.py           mutations that must fail -> results/negative.*
results/                    measured results
```

## What a certificate states

For `circuits/joltik/joltik-xor42-depth9.circ.txt` the generated file
`certs/circuits/joltik/joltik_xor42_depth9.lean` contains

```lean
def joltik_xor42_depth9_circuit : Circuit := { n := 16, gates := [(0, 1), (0, 8), ...], outputs := [some 43, ...] }
def joltik_xor42_depth9_matrix  : Matrix  := { n := 16, rows := [0x7341, 0x84c2, ...] }

theorem joltik_xor42_depth9_correct :
    Certified joltik_xor42_depth9_circuit joltik_xor42_depth9_matrix 42 9 :=
  check_sound _ _ _ _ (by decide +kernel)

def joltik_xor42_depth9_circuitFile : List Nat := [0x01254e4346462d30, ...]   -- the .circ.txt, byte for byte
def joltik_xor42_depth9_matrixFile  : List Nat := [0x01310a3136203136, ...]   -- the .mat.txt, byte for byte

theorem joltik_xor42_depth9_source :
    Parse.parseCircuit joltik_xor42_depth9_circuitFile = some joltik_xor42_depth9_circuit ∧
    Parse.parseMatrix joltik_xor42_depth9_matrixFile = some joltik_xor42_depth9_matrix := by
  decide +kernel

theorem joltik_xor42_depth9_file : ∃ c m,
    Parse.parseCircuit joltik_xor42_depth9_circuitFile = some c ∧
    Parse.parseMatrix joltik_xor42_depth9_matrixFile = some m ∧
    Certified c m 42 9 := ⟨_, _, joltik_xor42_depth9_source.1, joltik_xor42_depth9_source.2, joltik_xor42_depth9_correct⟩
```

and `Certified` (in [Spec.lean](XorCert/XorCert/Spec.lean), about 70 lines of definitions) means:

```lean
def Computes (c : Circuit) (m : Matrix) : Prop :=
  c.n = m.n ∧ WellFormed c ∧ ∀ x : Nat → Bool, c.eval x = m.apply x
def Certified (c : Circuit) (m : Matrix) (G D : Nat) : Prop :=
  Computes c m ∧ c.gateCount = G ∧ c.depth = D
```

* `c.eval x` runs the program on the input assignment `x` (signal `j < n` is `x j`, gate `k`
  defines signal `n + k` as the XOR of its two operands, or the negated XOR for a gate listed in
  `xnor`), and reads the outputs (a signal index, or `none` for a constant 0).
* `m.apply x` gives, for each row `r` (a bit mask: bit `j` = coefficient of input `j`), the XOR of
  the inputs `x j` selected by the row, XOR the row's constant (`consts`, empty for a linear map).
  `c.eval x = m.apply x` is a list equality: as many outputs as rows, each equal to its row.
* `WellFormed c`: gate `k` reads only signals `< n + k`; every output names an existing signal.
* `c.depth`: inputs have depth 0, a gate 1 + the larger operand depth; the circuit's depth is the
  largest output depth (a constant output has depth 0).  This is the convention of `check.py`
  and of NIST's G@D: G two-input gates, every output at depth ≤ D, and here also = D.

Unit rows (an output wired to an input), zero rows (`none`) and repeated rows (two outputs naming
the same signal) need no special case.  One map, `aes-sbox-bottom`, is affine (its matrix file
has output constants and its circuits have 3 XNOR gates); it is covered by `xnor`/`consts`.

## The theorems

```lean
theorem XorCert.check_sound (c : Circuit) (m : Matrix) (G D : Nat)
    (h : check c m G D = true) : Certified c m G D

theorem XorCert.check_complete (c : Circuit) (m : Matrix) (G D : Nat)
    (hrows : ∀ r ∈ m.rows, r < 2 ^ m.n) (h : Certified c m G D) : check c m G D = true
```

`#print axioms` (test/Axioms.lean and the end of every certificate):

```
'XorCert.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'XorCert.check_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'joltik_xor42_depth9_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'joltik_xor42_depth9_file' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No `sorry`, no `Lean.ofReduceBool` (no `native_decide`): every certificate in the results below
is checked by the kernel.

## The checker

[Check.lean](XorCert/XorCert/Check.lean) propagates one bit mask per signal: bit `j < n` says
whether input `j` is in the signal's XOR, bit `n` is its constant (flipped by an XNOR gate).
Input `j` has mask `2^j`, a gate the XOR of its operands' masks; `Nat.xor`, `Nat.beq`, `Nat.blt`,
`>>>`, `%` on literals are evaluated with GMP inside the kernel.  It rejects a gate that reads a
signal not yet defined, compares each output's mask with its row (and constant) and computes
every signal's depth; `check c m G D` also compares the gate count with `G` and the largest output
depth with `D`.  The signal table is a list, newest signal first.

The soundness proof shows that the checker's table, read in signal order, holds for every signal
a mask whose value on `x` (`dot mask n x ^^ mask.testBit n`) is the signal's value under
`Circuit.signals`, and the signal's depth under `Circuit.depths`, for every `x`.

## Trusted base

A certificate's `_file` theorem says: the circuit in the circuit file, read by `Parse.parseCircuit`,
computes the matrix in the matrix file, read by `Parse.parseMatrix`, with G gates and depth D.
To believe that you must trust:

1. **The Lean 4 kernel** (v4.36.0), including its GMP acceleration of `Nat` arithmetic on
   literals.  Not the compiler, not the elaborator's tactics: the proofs are `decide +kernel`,
   which hands the evaluation of `check ... = true` to the kernel only.
2. **The statement**: [Spec.lean](XorCert/XorCert/Spec.lean): what `Computes`, `depth`,
   `gateCount`, `Certified` mean.  Read it.
3. **The file-format parsers**: [Parse.lean](XorCert/XorCert/Parse.lean) defines what a NIST circuit
   file and a NIST matrix file mean (inputs from `Inputs:`, outputs from `Outputs:`, one
   `XOR z a b`/`XNOR z a b` per gate between `begin SLP` and `end SLP`, `%`/`#` comments; the
   matrix as `1 R C`, R·C bits row by row, optional R constants).  It is strict: a gate reading an
   undefined name, a redefined name, a repeated input, a gate other than XOR/XNOR or an unknown
   line inside the program makes the parse fail.  It accepts all 205 circuit files and 58 map
   files of circuits/, as `check.py` does.
4. **That the embedded bytes are the file**: the certificate holds each source file as 7-byte
   chunks (`0x01` + the bytes in hex).  The generator writes them; anyone can recheck a
   certificate against the files with

   ```bash
   python3 -c 'import re,sys; t=open(sys.argv[1]).read(); f=lambda n: b"".join(bytes.fromhex(h[4:]) for h in re.findall(r"0x01[0-9a-f]*", t.split("def "+n)[1].split("\n\n")[0])); print(f(sys.argv[4]+"_circuitFile")==open(sys.argv[2],"rb").read(), f(sys.argv[4]+"_matrixFile")==open(sys.argv[3],"rb").read())' CERT.lean CIRC.circ.txt MAT.mat.txt NAME
   ```

   (or compare the SHA-256 values in the certificate's header comment).

**Not trusted**: `gen_cert.py` (if it mistranslated a file, `_source` fails to check),
`certify.py`, the search engine, `check.py`.  The literals in `_correct` are there for readers;
`_source` ties them to the files.

**Not established by a certificate**:
* that `<map>.mat.txt` is the matrix of the cipher component it is named after (that is what
  `crosscheck.py` checks against NIST's own circuits; the certificate takes the file as given);
* optimality of anything;
* for engine records (`certify.py RUN_DIR`): the matrix comes from the run's target snapshot
  JSON and is translated by the generator, not parsed by Lean; the generator checks it against the
  snapshot's and the record's `matrix_sha256`.  The circuit is tied to the record's `.ncff`
  sidecar by `_source` when the sidecar exists and has no zero rows; the record JSON itself is
  translated by the generator.  For an affine target the engine searches the linear part only,
  and the certificate states the linear part only (said in its header).

## Running it

```bash
cd search/linear/lean/XorCert && lake build              # the library, ~10 s
lake env lean test/Axioms.lean                            # axioms, examples
cd .. && python3 gen_cert.py ../../../circuits/joltik/joltik-xor42-depth9.circ.txt -o /tmp/j.lean
(cd XorCert && lake env lean /tmp/j.lean)                 # check one certificate
python3 certify.py circuits --jobs 2                      # all 205 -> results/circuits.{json,md}
python3 certify.py circuits/aria                          # one map
python3 certify.py RUN_DIR --limit 50                     # engine records -> results/<run>.{json,md}
python3 negative_tests.py                                 # -> results/negative.{json,md}
```

`certify.py` options: `--jobs N` (default 2), `--filter REGEX`, `--limit N`, `--timeout S`,
`--max-mem-gb G` (per Lean process), `--native-fallback` (re-prove with `native_decide` a
certificate whose kernel proof timed out or ran out of memory; labelled `native_decide (WEAKER)`
in the results; not needed so far).  Each result records n, G, D, method, seconds, peak memory,
the axioms printed, and `check.py`'s verdict on the same file.

## Performance notes

Kernel reduction runs at very roughly 10 µs per reduction step, so the representation matters:

* `String` is unusable: a string literal is UTF-8 bytes, and decoding 640 characters took 30 s.
  Files are embedded as `Nat` literals instead.
* One literal for a whole file makes byte extraction quadratic; worse, extracting bytes from long
  literals of repetitive text (a matrix file's `0 1 0 0 1 ...`) was dramatically slow (minutes for
  8 KB), apparently because many distinct big intermediate numbers collide in the kernel's caches.
  Literals of 7 bytes (`< 2^57`) avoid both.
* The circuit parser maps names to signals with a binary trie over short keys (`t132` becomes
  `2·(128·132 + 't')`); a linear name table cost 30 s on the 725-gate circuit.
* Long `[...]` list literals are slow to elaborate (about 0.7 ms per element).

## Measured results (2026-12-12)

**Re-run on 2026-12-13**, after 56 circuits were added to `circuits/` and 59 removed: **205/205
circuits certified**, for all 58 maps that have a circuit; `results/circuits.{json,md}` hold this
run (total Lean time 1217 s, wall 245 s with 5 jobs; slowest: aria-xor416-depth3 27.4 s, aria-xor384-depth4 26.3 s, aria-xor383-depth8 26.1 s; largest peak
memory 2910 MB). The negative tests were re-run with bkl16-8x8-gf256-xor508-depth4 in place of the
removed 725@4 circuit: 36/36 as expected. The rest of this section is the run of 2026-12-12 on
the 208 circuits then in `circuits/`; some of the circuits it names have since been replaced.

Machine: WSL2 Ubuntu, 20 logical cores (3 used: `--jobs 3`), 31 GB RAM; Lean 4.36.0.
Times are per certificate (one `lake env lean` process: elaboration of the literals, the
kernel checks of `_correct` and `_source`, `#print axioms`), measured with `/usr/bin/time`.

**circuits/** ([results/circuits.md](results/circuits.md), [.json](results/circuits.json)):
**208/208 circuits certified**, for all 56 maps that have a circuit (qarma64, qarma128 and skinny
have a matrix file but no circuit of ours).  Every certificate is proved by `decide +kernel`
(none needed `native_decide`), every one includes the source link (`_source`, `_file`), and every
one prints only `[propext, Classical.choice, Quot.sound]`.  `circuits/check.py` accepts all 208
as well: no disagreement.

* total Lean time 1474 s (wall 493 s with 3 jobs); median 4.0 s per circuit
* slowest: fox-mu8-xor1078-depth5 43.5 s, khazad-xor1055-depth5 36.2 s, jpst17-8x8-gf256-inv-xor1027-depth5 34.4 s, whirlpool-maelstrom-xor759-depth5 29.5 s, skop15-8x8-gf256-inv-xor726-depth5 27.2 s
* largest peak memory 3095 MB (fox-mu8 1078@5)
* the largest by inputs: aria (128 inputs, 382..416 gates) 21.8 s at most; the largest by gates:
  fox-mu8-xor1078-depth5 (1078 gates), khazad-xor1055-depth5, jpst17-8x8-gf256-inv-xor1027-depth5;
  bkl16-8x8-gf256-xor725-depth4 23.1 s.

Per map (all circuits of the map; G@D as certified):

| map | n | circuits | G@D certified | max s | max MB |
|---|---|---|---|---|---|
| aes-invmixcolumns | 32 | 10 | 88@17 89@15 90@12 92@11 93@10 94@9 96@8 101@7 104@6 118@5 | 4.0 | 861 |
| aes-mixcolumns | 32 | 3 | 88@5 89@4 97@3 | 2.6 | 810 |
| aes-sbox-bottom | 18 | 2 | 28@5 29@4 | 1.1 | 594 |
| anubis-clefia-m0 | 32 | 3 | 91@8 92@6 95@5 | 2.7 | 801 |
| aria | 128 | 4 | 382@10 383@8 384@4 416@3 | 21.8 | 2917 |
| bkl16-4x4-gf16 | 16 | 1 | 40@4 | 1.5 | 618 |
| bkl16-4x4-gf256 | 32 | 2 | 101@5 102@4 | 3.5 | 814 |
| bkl16-8x8-gf256 | 64 | 4 | 439@9 456@8 494@5 725@4 | 23.1 | 2390 |
| clefia-m1 | 32 | 7 | 99@10 100@9 101@8 102@7 103@6 105@5 113@4 | 3.5 | 836 |
| fides-midori-mantis | 16 | 1 | 24@2 | 1.2 | 584 |
| fox-mu4 | 32 | 6 | 119@9 120@8 121@7 122@6 128@5 141@4 | 4.3 | 900 |
| fox-mu8 | 64 | 7 | 500@11 502@10 512@9 539@8 599@7 605@6 1078@5 | 43.5 | 3095 |
| grostl | 64 | 7 | 349@15 360@14 362@13 364@11 404@10 455@8 502@5 | 13.8 | 1950 |
| joltik | 16 | 4 | 42@9 43@6 44@4 46@3 | 1.5 | 630 |
| jpst17-4x4-gf16 | 16 | 3 | 39@6 40@5 41@4 | 1.4 | 624 |
| jpst17-4x4-gf16-inv | 16 | 3 | 40@6 41@5 43@4 | 1.5 | 626 |
| jpst17-4x4-gf256 | 32 | 3 | 78@6 80@5 82@4 | 2.7 | 778 |
| jpst17-4x4-gf256-inv | 32 | 4 | 80@6 82@5 84@4 94@3 | 3.4 | 798 |
| jpst17-8x8-gf256-inv | 64 | 5 | 492@12 493@11 494@10 641@6 1027@5 | 34.4 | 2988 |
| khazad | 64 | 8 | 340@15 344@14 432@11 433@10 460@9 477@8 478@6 1055@5 | 36.2 | 3045 |
| klsw17-m-4x4-gf16 | 16 | 2 | 32@6 36@4 | 1.3 | 612 |
| klsw17-m-4x4-gf256 | 32 | 2 | 64@6 72@4 | 2.4 | 759 |
| klsw17-m-4x4-gf256-inv | 32 | 3 | 74@6 75@5 76@4 | 2.5 | 770 |
| klsw17-m-8x8-gf16-0x13 | 32 | 3 | 161@10 171@9 178@6 | 4.2 | 980 |
| klsw17-m-8x8-gf16-0x13-inv | 32 | 4 | 162@13 163@11 164@10 191@6 | 4.7 | 1010 |
| klsw17-m-8x8-gf256 | 64 | 4 | 321@10 327@9 346@8 347@6 | 10.4 | 1637 |
| klsw17-m-8x8-gf256-inv | 64 | 7 | 324@21 325@16 326@13 327@12 338@11 490@6 868@5 | 26.9 | 2701 |
| ls16-4x4-gf16 | 16 | 1 | 43@3 | 1.4 | 622 |
| ls16-4x4-gf256 | 32 | 1 | 103@4 | 2.7 | 815 |
| ls16-8x8-gf256 | 64 | 2 | 403@8 411@5 | 12.7 | 1756 |
| lw16-4x4-gf16 | 16 | 1 | 43@3 | 1.3 | 622 |
| lw16-4x4-gf16-inv | 16 | 3 | 42@9 43@7 44@4 | 1.6 | 629 |
| lw16-4x4-gf256 | 32 | 2 | 96@4 102@3 | 2.8 | 810 |
| lw16-4x4-gf256-inv-circ | 32 | 4 | 81@10 82@5 86@4 126@3 | 3.2 | 856 |
| lw16-4x4-gf256-inv-had | 32 | 2 | 84@5 85@4 | 2.5 | 784 |
| pride-l0 | 16 | 1 | 24@2 | 1.1 | 590 |
| prince-m0 | 16 | 1 | 24@2 | 1.1 | 582 |
| skop15-4x4-gf16 | 16 | 2 | 43@5 45@4 | 1.3 | 628 |
| skop15-4x4-gf16-inv | 16 | 3 | 42@9 43@7 44@4 | 1.5 | 630 |
| skop15-4x4-gf256 | 32 | 3 | 87@7 88@6 89@4 | 2.6 | 794 |
| skop15-4x4-gf256-inv | 32 | 5 | 85@9 86@7 88@6 89@5 90@4 | 2.9 | 795 |
| skop15-8x8-gf16 | 32 | 10 | 146@14 147@13 149@12 157@11 158@10 166@9 174@8 196@7 203@5 361@4 | 8.7 | 1338 |
| skop15-8x8-gf16-inv | 32 | 2 | 163@10 192@6 | 4.6 | 1010 |
| skop15-8x8-gf256 | 64 | 4 | 416@9 417@8 447@6 712@5 | 22.9 | 2370 |
| skop15-8x8-gf256-inv | 64 | 5 | 318@14 322@13 323@12 408@6 726@5 | 27.2 | 2395 |
| small-scale-aes | 16 | 3 | 42@5 44@4 63@3 | 1.9 | 662 |
| ss16-4x4-gf16 | 16 | 1 | 40@4 | 1.5 | 617 |
| ss16-4x4-gf16-inv | 16 | 2 | 37@5 38@4 | 1.5 | 616 |
| ss16-4x4-gf256 | 32 | 3 | 96@5 98@4 103@3 | 3.6 | 814 |
| ss16-4x4-gf256-inv | 32 | 4 | 88@10 90@9 91@8 92@5 | 4.0 | 803 |
| ss17-8x8-gf16 | 32 | 6 | 160@11 161@10 164@9 174@8 194@5 335@4 | 9.1 | 1290 |
| ss17-8x8-gf256 | 64 | 3 | 389@10 390@8 418@5 | 15.6 | 1769 |
| twofish | 32 | 6 | 106@11 107@10 108@8 109@7 119@5 141@4 | 4.7 | 900 |
| whirlpool-maelstrom | 64 | 5 | 390@10 391@9 395@8 416@6 759@5 | 29.5 | 2461 |
| whirlwind-m0 | 32 | 5 | 163@19 164@16 165@15 170@14 187@6 | 5.7 | 992 |
| whirlwind-m1 | 32 | 6 | 170@19 171@18 172@15 175@14 185@13 200@6 | 5.5 | 1020 |

**Engine run directories** (`certify.py RUN_DIR`):

| run | target | records | certified | Lean total | slowest |
|---|---|---|---|---|---|
| an xorflux9 `quick` run, depth cap 9 ([results/xf-bottom-cap9.md](results/xf-bottom-cap9.md)) | AES S-box bottom layer (18 inputs) | 49 | 49 | 39 s | 1.0 s |
| a v8 campaign of 2026-10-29, first 120 of 2920 records (`--limit 120`; [results/hunt89at4-first120.md](results/hunt89at4-first120.md)) | AES MixColumns | 120 | 120 | 272 s | 3.1 s |

Neither run directory is in the repository.

All with the source link to the record's `.ncff` sidecar and the same three axioms.

**Negative tests** ([results/negative.md](results/negative.md)): 36/36 as expected.  For each of
joltik-xor42-depth9, aes-sbox-bottom-xor28-depth5 and bkl16-8x8-gf256-xor508-depth4 the original
certificate checks, and each of the following makes it fail: one gate operand changed, a gate
dropped (claim G-1), an output index changed, a forward reference, depth claimed D-1, gates claimed
G-1, depth claimed D+1, one matrix bit flipped, one gate turned into XNOR (all: `_correct` fails);
one byte of the embedded matrix file flipped, one operand name in the embedded circuit file
changed (both: `_source` fails).

**A failure mode seen once, not a certificate failure**: in the first full run, 6 of 208 Lean
processes were killed by SIGABRT (`dmesg`: WSL crash capture of `lean`, signal 6), which certify.py
reported as failures with no Lean output.  The cause was the `ulimit -v 12G` that certify.py then
set per process; all 6 checked in seconds without it, and the limit is now off by default.  The
table above is a clean run without the limit.
