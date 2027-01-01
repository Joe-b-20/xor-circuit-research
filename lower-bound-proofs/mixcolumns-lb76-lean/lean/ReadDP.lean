import ReadPalette
import ReadSixteen

namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open TwoHoles
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def affectedRead (r : Nib) (f : Nat → Bool) (i : Nat) : Nib :=
  if f i then columnSig i ^^^ r else columnSig i

def viable (r : Nib) (f : Nat → Bool) (D : List Nib) : Bool :=
  decide ((axes8.filter fun i => !D.contains (affectedRead r f i)).length ≤ 1) ||
  [1,2,4,8].any fun u => D.any fun s =>
    s &&& u == 0 && axes8.all (fun i =>
      D.contains (affectedRead r f i ^^^ (if u &&& columnSig i = 0 then 0 else s)))

def displacement2 (f : Nat → Bool) : Nib :=
  BitVec.ofBool (f 26) ++ BitVec.ofBool (f 18) ++ BitVec.ofBool (f 10) ++ BitVec.ofBool (f 2)

def permitted (r y : Nib) (a b : Nat) : Prop :=
  r ≠ 0 ∧ 2 ≤ a+b ∧ 1 ≤ b ∧
  ((r = 5 ∨ r = 10 ∨ r = 15) → 3 ≤ a+b) ∧
  (a = 0 → b = 2 → r ∈ [3,6,9,12] ∧ y ∈ [3,6,9,12] ∧ r ≠ y)

instance (r y : Nib) (a b : Nat) : Decidable (permitted r y a b) := by
  unfold permitted
  infer_instance

theorem coverageCheck : ∀ r : Nib, ∀ a b c d e f g h : Bool,
    let t := sample a b c d e f g h
    permitted r (displacement2 t) ((axes 1).filter t).length ((axes 2).filter t).length ∨
    (extensions.all fun D => !D.contains r || !viable r t D) = true := by native_decide
end MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
