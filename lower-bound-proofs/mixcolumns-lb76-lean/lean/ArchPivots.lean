import ArchForeign
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
def samePrice (t : Nat) (x y : Nib) :=
  if t = 7 then
    if dot 15 x || dot 15 y then 16 else 18
  else if atoms4.contains (x ^^^ y) then 8 else 9

def patch (t : Nat) (x y f u : Nib) :=
  let pr := fun z => z ^^^ (if dot f z then x else 0) ^^^ (if dot u z then y else 0)
  assemble t (x :: y :: atoms4) ((x ^^^ y) :: keys.map pr) 4

def checked (t : Nat) (x y f u : Nib) : Prop :=
  let X := Replay.spread t x
  let Y := Replay.spread t y
  let R := double t t X Y f u
  let G := patch t x y f u
  let I := X :: Y :: (0:Mask) :: inputs
  let S := G.map val ++ I
  R X = 0 ∧ R Y = 0 ∧ readyList I G ∧ S.contains (X ^^^ Y) ∧
    keys.all (fun z => S.contains (R (Replay.spread t z))) = true ∧
    G.length + Ripple.changed R ≤ samePrice t x y

instance (t : Nat) (x y f u : Nib) : Decidable (checked t x y f u) := by
  unfold checked;infer_instance

theorem checkAll : ∀ t ∈ positions, ∀ x y : Nib, x ≠ 0 → y ≠ 0 → x ≠ y →
    ∃ f u : Nib, checked t x y f u := by native_decide
end Bridge

end
end MC.Cut.Strip.Fold
