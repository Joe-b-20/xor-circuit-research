import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
def ports : List MC.Side.Val := [1,2,4,8] ++ MC.Side.targets

def untouched (H : List MC.Side.Val) :=
  ports.filter fun x => !(H.any fun h => (MC.Side.base ++ MC.Side.targets ++ H).contains (x ^^^ h))

/-- The two nontrivial bounds are sharp, attained by [85] and [3,7]. -/
theorem untouchedCount (H : List MC.Side.Val)
    (valid : ∀ h ∈ H, h ∉ MC.Side.base ++ MC.Side.targets) :
    (if H.length = 0 then 12 else if H.length = 1 then 8 else if H.length = 2 then 5 else 0)
      ≤ (untouched H).length := by
  match H with
  | [] => decide
  | [a] =>
    have one : ∀ u : MC.Side.Val, u ∉ MC.Side.base ++ MC.Side.targets →
        8 ≤ (untouched [u]).length := by native_decide
    exact one a (valid _ List.mem_cons_self)
  | [a,b] =>
    have two : ∀ u v : MC.Side.Val, u ∉ MC.Side.base ++ MC.Side.targets →
        v ∉ MC.Side.base ++ MC.Side.targets → 5 ≤ (untouched [u,v]).length := by native_decide
    exact two a b (valid _ List.mem_cons_self) (valid _ (List.mem_cons_of_mem _ List.mem_cons_self))
  | _::_::_::_ => simp
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
