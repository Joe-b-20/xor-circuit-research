import Std

/-!
One column, little-endian bits within each byte.  A signal is a coefficient
vector over GF(2).  Thus the input coordinate i is represented by 2^i and
a gate is vector XOR, including when the operands overlap.

The list of gates is newest first. Operands are masks, so any previous wire
carrying the required value may be used. No restrictions on repetitions,
zero, output reuse, fan-out or depth are built into WellFormed.
-/
namespace MC
abbrev Mask := BitVec 32
abbrev Gate := Mask × Mask
def val (g : Gate) : Mask := g.1 ^^^ g.2
def unit (i : Nat) : Mask := 1#32 <<< i
def inputs := (List.range 32).map unit

def bitAt (c j : Nat) := unit (8 * (c % 4) + j)

/-- Row j of multiplication by 02, reducing x^8 by x^4 + x^3 + x + 1. -/
def twice (c j : Nat) : Mask :=
  (if j = 0 then 0 else bitAt c (j - 1)) ^^^
  (if (0x1b >>> j) &&& 1 = 1 then bitAt c 7 else 0)

/-- Row of the circulant byte matrix with first row [02,03,01,01]. -/
def row (i : Nat) : Mask :=
  let c := i / 8
  let j := i % 8
  twice c j ^^^ (twice (c+1) j ^^^ bitAt (c+1) j) ^^^
    bitAt (c+2) j ^^^ bitAt (c+3) j

def outputs := (List.range 32).map row
def wires (gs : List Gate) : List Mask := gs.map val ++ inputs

def wellFormed : List Gate → Bool
  | [] => true
  | g :: gs => (wires gs).contains g.1 && (wires gs).contains g.2 && wellFormed gs

def Computes (gs : List Gate) : Prop :=
  wellFormed gs = true ∧ ∀ o ∈ outputs, o ∈ wires gs

def Optimal88 : Prop :=
  (∃ gs, Computes gs ∧ gs.length = 88) ∧ (∀ gs, Computes gs → 88 ≤ gs.length)

theorem wf_cons {g : Gate} {gs : List Gate} :
    wellFormed (g :: gs) = true ↔
    (g.1 ∈ wires gs ∧ g.2 ∈ wires gs) ∧ wellFormed gs = true := by
  simp only [wellFormed, Bool.and_eq_true, List.contains_iff_mem]

@[simp] theorem wires_cons (g : Gate) (gs : List Gate) :
    wires (g :: gs) = val g :: wires gs := rfl

/-- Reconstruct by wire number. The optional result records invalid indices.
The second component of each wire is the gate depth, with inputs at depth 0. -/
abbrev Wire := Mask × Nat
def replay (gs : List (Nat × Nat)) : Option (List Gate × List Wire) :=
  gs.foldl (fun state ij => do
    let (gates, ws) ← state
    let a ← ws[ij.1]?
    let b ← ws[ij.2]?
    let g := (a.1,b.1)
    return (g :: gates, ws ++ [(val g, 1 + max a.2 b.2)]))
    (some ([],inputs.map (fun a => (a,0))))

end MC
