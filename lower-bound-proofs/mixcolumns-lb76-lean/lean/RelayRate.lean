import RelayAll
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
theorem outsideEighty (p : Valid F) (s : r ∈ blocks) :
    2 * ((affected F).filter fun i => i != r).length +
    ((branchBlocks F).filter fun i => i != r).length + 80 ≤ outsideCost F r := by
  have h := outsideBound p s _ (Trail.floorIn p)
  have e : restSum r (guaranteed F) = 2 * ((affected F).filter fun i => i != r).length +
      ((branchBlocks F).filter fun i => i != r).length := by
    unfold restSum branchBlocks affected
    generalize blocks = L
    induction L with
    | nil => simp
    | cons i L ih =>
      cases e : (i != r) <;> by_cases a : crosses F i <;>
        by_cases b : ¬Single F (atBlock i) ∨ Forked F i <;>
        simp only [List.filter_cons,e,guaranteed,a,b,decide_true,decide_false,
          Bool.false_eq_true,↓reduceIte,List.length_cons,List.map_cons,List.sum_cons] at ih ⊢ <;> omega
  omega
end
end MC.Cut.Strip.Fold
