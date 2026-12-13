# Negative tests

Each mutated certificate must fail to check (the original must check).

| circuit | mutation | change | Lean exit | theorems that fail | as expected |
|---|---|---|---|---|---|
| joltik-xor42-depth9.circ.txt | original | unchanged | 0 | - | yes |
| joltik-xor42-depth9.circ.txt | operand | gate 29: (42,43) -> (42,0) | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | drop-gate | gate 19 removed (claim G-1) | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | output | output 9: 32 -> 57 | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | forward-ref | gate 6 reads signal 23 | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | depth-1 | claim depth 8 | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | gates-1 | claim 41 gates | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | depth+1 | claim depth 10 | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | matrix-bit | row 5 bit 15 flipped | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | xnor | gate 41 made XNOR | 1 | joltik_xor42_depth9_correct | yes |
| joltik-xor42-depth9.circ.txt | src-matrix | matrix file byte 8 flipped | 1 | joltik_xor42_depth9_source | yes |
| joltik-xor42-depth9.circ.txt | src-circuit | circuit file: x10 -> x0 in 'XOR t19 x10 t12' | 1 | joltik_xor42_depth9_source | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | original | unchanged | 0 | - | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | operand | gate 24: (30,38) -> (30,0) | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | drop-gate | gate 17 removed (claim G-1) | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | output | output 0: 38 -> 45 | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | forward-ref | gate 2 reads signal 21 | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | depth-1 | claim depth 4 | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | gates-1 | claim 27 gates | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | depth+1 | claim depth 6 | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | matrix-bit | row 2 bit 11 flipped | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | xnor | gate 26 made XNOR | 1 | aes_sbox_bottom_xor28_depth5_correct | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | src-matrix | matrix file byte 7 flipped | 1 | aes_sbox_bottom_xor28_depth5_source | yes |
| aes-sbox-bottom-xor28-depth5.circ.txt | src-circuit | circuit file: x6 -> x0 in 'XOR t15 x6 t7' | 1 | aes_sbox_bottom_xor28_depth5_source | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | original | unchanged | 0 | - | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | operand | gate 444: (398,323) -> (398,0) | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | drop-gate | gate 237 removed (claim G-1) | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | output | output 29: 550 -> 571 | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | forward-ref | gate 379 reads signal 444 | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | depth-1 | claim depth 3 | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | gates-1 | claim 507 gates | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | depth+1 | claim depth 5 | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | matrix-bit | row 63 bit 48 flipped | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | xnor | gate 507 made XNOR | 1 | bkl16_8x8_gf256_xor508_depth4_correct | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | src-matrix | matrix file byte 8 flipped | 1 | bkl16_8x8_gf256_xor508_depth4_source | yes |
| bkl16-8x8-gf256-xor508-depth4.circ.txt | src-circuit | circuit file: t43 -> x0 in 'XOR t255 t43 t127' | 1 | bkl16_8x8_gf256_xor508_depth4_source | yes |
