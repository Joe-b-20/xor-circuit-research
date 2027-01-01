import ReachSpace
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

namespace Slice
open MC.Side (Val)
def spaces : List (List Nib) := [
[0,1,2,3,4,5,6,7],[0,1,2,3,8,9,10,11],[0,1,2,3,12,13,14,15],
[0,1,4,5,8,9,12,13],[0,1,4,5,10,11,14,15],[0,1,6,7,8,9,14,15],[0,1,6,7,10,11,12,13],
[0,2,4,6,8,10,12,14],[0,2,4,6,9,11,13,15],[0,2,5,7,8,10,13,15],[0,2,5,7,9,11,12,14],
[0,3,4,7,8,11,12,15],[0,3,4,7,9,10,13,14],[0,3,5,6,8,11,13,14],[0,3,5,6,9,10,12,15]]

def close (K : List Val) : Nat → List Val → List Val
| 0, A => A
| n+1, A =>
  let B := MC.Side.base ++ K.filter fun t => A.contains t || A.any fun v => A.contains (v ^^^ t)
  if B == A then A else close K n B

def blockedAt (K : List Val) (S R : List Nib) :=
  let A := close K 10 (MC.Side.base ++ K.filter fun t => R.contains (t.extractLsb' 0 4))
  R.contains 0 && R.all (fun x => R.all fun y => R.contains (x ^^^ y)) &&
  MC.Side.base.all A.contains && A.all (fun x => !(S.contains (x.extractLsb' 0 4)) || R.contains (x.extractLsb' 0 4)) &&
  K.all (fun x => !(R.contains (x.extractLsb' 0 4)) || A.contains x) &&
  A.all (fun x => A.all fun y => !(K.contains (x ^^^ y)) || A.contains (x ^^^ y)) &&
  !(MC.Side.targets.all A.contains)

def scan (x y : Val) :=
  let T := MC.Side.TwoBlock.required x y
  (T.length > 5 : Bool) || spaces.all fun S =>
    !(T.all fun t => S.contains (t.extractLsb' 0 4)) ||
    blockedAt (MC.Side.targets ++ [x,y]) S S || blockedAt (MC.Side.targets ++ [x,y]) S (S.filter ([0,1,2,4,8] : List Nib).contains)

theorem checked : ∀ x y, scan x y = true := by native_decide
theorem cover : ∀ x y z : Nib, ∃ S ∈ spaces, nibSums [x,y,z] ⊆ S := by native_decide
theorem valid : ∀ S ∈ spaces, (∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S) ∧
    (MC.Side.targets.filter fun t => S.contains (t.extractLsb' 0 4)).length ≤ 5 := by native_decide

end Slice
end
end MC.Cut.Strip.Fold.Triad.TwoGap
