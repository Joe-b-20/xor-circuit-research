import XorCert

/-!
Axioms of the main theorems, and two tiny certificates checked by the kernel.
Run: `lake env lean test/Axioms.lean` (in search/linear/lean/XorCert).
-/

open XorCert

#print axioms check_sound
#print axioms check_complete

/-- y0 = x0 ⊕ x1 ⊕ x2, y1 = x0 ⊕ x1, y2 = 0, y3 = x2 (an output wired to an input),
y4 = x0 ⊕ x1 (a repeated row). -/
def tinyC : Circuit := { n := 3, gates := [(0, 1), (3, 2)],
                         outputs := [some 4, some 3, none, some 2, some 3] }
def tinyM : Matrix := { n := 3, rows := [0b111, 0b011, 0, 0b100, 0b011] }

theorem tiny_correct : Certified tinyC tinyM 2 2 := check_sound _ _ _ _ (by decide +kernel)
#print axioms tiny_correct

/-- An affine example: y0 = ¬(x0 ⊕ x1) with one XNOR gate, constant 1. -/
def affC : Circuit := { n := 2, gates := [(0, 1)], outputs := [some 2], xnor := [0] }
def affM : Matrix := { n := 2, rows := [0b11], consts := [true] }

theorem aff_correct : Certified affC affM 1 1 := check_sound _ _ _ _ (by decide +kernel)
#print axioms aff_correct

/-- What `Certified` unfolds to, on an explicit input: -/
example : tinyC.eval (fun i => i == 0) = [true, true, false, false, true] := by decide

/-- The checker rejects wrong claims. -/
example : check tinyC tinyM 2 1 = false := by decide +kernel     -- wrong depth
example : check tinyC tinyM 1 2 = false := by decide +kernel     -- wrong gate count
example : check { tinyC with gates := [(0, 1), (3, 3)] } tinyM 2 2 = false := by decide +kernel
example : check { tinyC with gates := [(0, 1), (4, 2)] } tinyM 2 2 = false := by decide +kernel  -- forward reference
example : check { tinyC with outputs := [some 4, some 3, none, some 2, some 5] } tinyM 2 2 = false := by decide +kernel
example : check affC { affM with consts := [] } 1 1 = false := by decide +kernel

/-- The parser on a small file, given as 7-byte chunks (`0x01` + bytes) of the text
"Inputs: x0:x1⏎Outputs: y0⏎begin SLP⏎XOR y0 x0 x1 % a comment⏎end SLP⏎end circuit⏎". -/
example : Parse.parseCircuit
    [0x01496e707574733a, 0x012078303a78310a, 0x014f757470757473, 0x013a2079300a6265,
     0x0167696e20534c50, 0x010a584f52207930, 0x0120783020783120, 0x0125206120636f6d,
     0x016d656e740a656e, 0x016420534c500a65, 0x016e642063697263, 0x017569740a]
    = some { n := 2, gates := [(0, 1)], outputs := [some 2] } := by decide +kernel
