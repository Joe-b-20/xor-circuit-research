import StripColumn
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {I J : Word} {A B : Board} {D Q : List Gate} {j : Nat}
-- The XOR of three independent even patterns reconstructs the diagonal.
def diagWord (j : Nat) (x : Mask) :=
  let a := x.getLsbD (prev j)
  let b := x.getLsbD (prev j+8)
  let c := x.getLsbD (prev j+16)
  let u : Mask := if j = 1 then 0x81 else 0x88
  let v : Mask := if j = 1 then 0x8100 else 0x8800
  let w : Mask := if j = 1 then 0x810000 else 0x880000
  let z : Mask := if j = 1 then 0x81000000 else 0x88000000
  (if a then u else 0) ^^^ (if b then v else 0) ^^^ (if c then w else 0) ^^^
    (if a ^^ b ^^ c then z else 0)
def residue (j : Nat) (x : Mask) := (x &&& ~~~stripe j) ^^^ diagWord j x

theorem resAdd (j : Nat) (b : j = 1 ∨ j = 4) (x y : Mask) :
    residue j (x ^^^ y) = residue j x ^^^ residue j y := by
  rcases b with rfl|rfl <;> unfold residue diagWord prev stripe <;> bv_decide

theorem pureResidue (j : Nat) (x : Mask) (m : x &&& stripe j = x)
    (b : j = 1 ∨ j = 4) : residue j x = 0 := by
  rcases b with rfl|rfl <;> unfold residue diagWord prev stripe at * <;> bv_decide

theorem exactRows (j : Nat) (b : j = 1 ∨ j = 4) :
    ∀ x ∈ primary (col j), residue j x = 0 := by
  suffices (primary (col j)).all (fun x => residue j x == 0) by
    simpa only [List.all_eq_true,beq_iff_eq] using this
  rcases b with rfl|rfl <;> native_decide

theorem highOnly (j : Nat) (x : Mask) (m : x &&& stripe 7 = x)
    (b : j = 1 ∨ j = 4) : residue j x = x := by
  rcases b with rfl|rfl <;> unfold residue diagWord prev stripe at * <;> bv_decide
end MC.Cut.Strip.Joint
