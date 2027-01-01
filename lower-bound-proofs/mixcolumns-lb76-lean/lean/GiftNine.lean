import GiftBudget
import GiftBound
import StraightGate
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem fourForFree (p : Routes.Valid F) (c : Clean F [5,6,7])
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    4 ≤ (bank F).length := by
  have h : ¬(¬Single F (atBlock 2) ∨ Forked F 2) := fun q =>
    z (List.mem_filter.mpr ⟨m,decide_eq_true q⟩)
  obtain ⟨T,i,a,j,b,q⟩ : Single F (atBlock 2) := Classical.byContradiction fun n => h (.inl n)
  obtain ⟨d,_,_,_,_,_,_,_,w⟩ := singleExit p q (fun n => h (.inr n))
  letI : MC.Gift.Seed := ⟨image (val d.2)⟩
  exact MC.Gift.lower (freeExit p c d w)

theorem straightNine (p : Routes.Valid F) (l : F.length ≤ 77) (q : routedCost F = 95)
    (n : (branchBlocks F).length = 0) : (F.filter Triple.helper).length ≤ 9 := by
  obtain ⟨a,r,_⟩ := edge95 p l q
  have st := straightPrice p l q a n
  have s := (Drop.straightSet p l a r st).1
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) sub (by decide)
  have u := priceOfClean p c st
  have v := fourForFree p c (by simp [s]) (by rw [List.eq_nil_of_length_eq_zero n];simp)
  unfold LastPressure.pressure at u
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
