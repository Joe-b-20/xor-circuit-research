import StageDebt
import OptionalGift

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
variable {F : Plan}
theorem tail567 (p : Valid F) :
    32 + (if Joint.paid F.root 4 = 0 then 0 else 1) ≤ blockCost F 5 + blockCost F 6 + blockCost F 7 + Joint.paid F.root 4 := by
  obtain ⟨l,u,b⟩ := linkCost p (i:=5) (by decide)
  obtain ⟨m,v,_⟩ := linkCost p (i:=6) (by decide)
  have d := (linkCost p (i:=7) (by decide)).1
  rw [show prev 5 = 4 by decide] at u b
  rw [show prev 6 = 5 by decide] at v
  have a : gain F 4 ≤ Joint.paid F.root 4 := (charge p (i:=4) (by decide)).1
  have c : gain F 4 = 2 → 3 ≤ Joint.paid F.root 4 := fun h =>
    (charge p (i:=4) (by decide)).2.1 ((gainBound p (i:=4) (by decide)).2.2.1.mp h)
  have y := (gainBound p (i:=4) (by decide)).2.1
  have z := (gainBound p (i:=5) (by decide)).2.1
  by_cases k : Joint.paid F.root 4 = 0
  · rw [if_pos k];omega
  rw [if_neg k]
  by_cases h : gain F 5 = 2
  · have t := b ((gainBound p (i:=5) (by decide)).2.2.1.mp h)
    have e : cost (W F 4) ≤ Joint.paid F.root 4 := entryPrice p.fr (i:=4) (by decide)
    obtain ⟨q,_,_,_,r,_⟩ := stagePoints F 4
    omega
  omega
end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- No assumption about route length or saturation. -/
theorem arbitraryClean (p : Routes.Valid F) (c : Clean F [5,6,7]) :
    pressure F + (bank F).length + 36 + (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.tail567 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  have q := LastPressure.limit p (by decide) (by decide) c 2 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a
  have x5 := w 5 (by decide)
  have x6 := w 6 (by decide)
  have x7 := w 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x5 x6 x7
  have u : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + spareCount F [5,6,7] 2 := by
    unfold bank spare Joint.paid spareCount
    simp only [List.length_map,List.length_append]
  omega


theorem arbitraryUnbranched (p : Routes.Valid F) (c : Clean F [5,6,7])
    (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    67 + (F.filter Triple.helper).length + (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have u := arbitraryClean p c
  have := fourForFree p c m z
  unfold LastPressure.pressure at u
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  omega

theorem anyCost76 (p : Routes.Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (z : 2 ∉ branchBlocks F) : (F.filter Triple.helper).length ≤ 9 ∧
      (9 ≤ (F.filter Triple.helper).length → Joint.paid F 4 = 0) := by
  have k : affected F ⊆ [0,2,3] := by rw [s];decide
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) k (by decide)
  have u := arbitraryUnbranched p c (by simp [s]) z
  split at u <;> omega

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
