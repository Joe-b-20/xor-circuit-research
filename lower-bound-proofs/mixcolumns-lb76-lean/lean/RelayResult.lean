import RelayEdge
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

namespace Relay

/-- Necessary conditions on a witness against the unrestricted lower bound. -/
structure Obstruction (F : List Gate) : Prop where
  old : Fold.Obstruction F
  pairBills : 14 ≤ budgetPair F 0 ∧ 17 ≤ budgetPair F 3
  outside : ∀ r ∈ blocks, ∀ d : Rate, (∀ i, CanSave F i (d i)) →
    80 + restSum r d ≤ outsideCost F r
  alone : ∀ r, affected F = [r] → 80 ≤ F.length
  small : F.length ≤ 79 → 2 ≤ (affected F).length
  oneDirection : ∀ t T, Global F t T → t ≠ 7 → 83 + (chargedArms F T).length ≤ F.length
  twoDirections : ∀ t w X Y, t ∈ positions → w ∈ positions → localTo t X → localTo w Y →
    X ∈ stage F → Y ∈ stage F → X ≠ 0 → Y ≠ 0 → X ≠ Y → t ≠ 7 → w ≠ 7 →
    (∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) →
    78 + (F.filter (zeroGate F X Y)).length ≤ F.length
  floor : routedCost F ≤ 92 → 79 ≤ F.length
  short : F.length ≤ 78 → 93 ≤ routedCost F ∧ 15 + Routes.absent F ≤ repeats F ∧
    ((affected F).length = 2 → 1 ≤ (branchBlocks F).length)
  edge : F.length ≤ 78 → routedCost F ≤ 93 →
    routedCost F = 93 ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧
    ∃ r s, At93 F r s ∧ ∃ t X, Band F r t X ∧ ¬Forked F r ∧ Edge93 F s
  tiny : F.length ≤ 77 → 93 ≤ routedCost F ∧ 16 + Routes.absent F ≤ repeats F ∧
    ((affected F).length = 2 → 1 ≤ (branchBlocks F).length)
  next93 : F.length ≤ 77 → routedCost F ≤ 93 →
    routedCost F = 93 ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧
    ∃ r s, At93 F r s ∧ ∃ t X, Band F r t X ∧ ¬Forked F r ∧ refined93 F r s t X

theorem strengthen (o : Fold.Obstruction F) : Obstruction F := by
  have p := o.old.old.base.base.old.old.1.old.old.valid
  refine ⟨o,groupCosts p,fun _ s => outsideBound p s,fun _ h => alone80 p h,
    minimumTwo p,fun _ _ q => q.ordinary,fun _ _ _ _ => planeBound p,floor79 p,
    fun l => ⟨(below79 p l).1,(below79 p l).2,branch79 p l⟩,?_,fun l => ⟨(below78 p l).1,(below78 p l).2,mustBranch p l⟩,?_⟩
  · intro l v
    obtain ⟨a,b,c,r,s,q⟩ := limit93 p l v
    exact ⟨a,b,c,r,s,q,q.edge p l⟩
  intro l v
  obtain ⟨a,b,c,r,s,q⟩ := case93 p l v
  exact ⟨a,b,c,r,s,q,q.refined p l⟩

theorem reduction88 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction F := by
  obtain ⟨F,w,y⟩ := Fold.reduction88 h l
  exact ⟨F,w,strengthen y⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Obstruction F := by
  rw [Fold.optimalIff88]
  constructor
  · rintro h ⟨F,y⟩
    exact h ⟨F,y.old⟩
  rintro h ⟨F,y⟩
  exact h ⟨F,strengthen y⟩

end Relay

end
end MC.Cut.Strip.Fold
