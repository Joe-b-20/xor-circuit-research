import StageDebt
import GiftApply

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
variable {F : Plan}
theorem clean567 (p : Valid F) (l : totalCost F ≤ 89) (miss : gain F 1 = 0 ∨ gain F 2 = 0) :
    33 ≤ blockCost F 5 + blockCost F 6 + blockCost F 7 + Joint.paid F.root 4 := by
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
  have pos : 1 ≤ Joint.paid F.root 4 := by
    have := (regionalDebt p).2.2
    have := (gainBound p (i:=6) (by decide)).2.1
    have : allowance (Joint.paid F.root 7) ≤ 2 := by unfold allowance;split;decide;split <;> decide
    unfold rightDebt leftDebt at *
    simp only at *
    split at * <;> omega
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

theorem priceOfClean (p : Routes.Valid F) (c : Clean F [5,6,7]) (st : Physical.Straight95 F) :
    pressure F + (bank F).length ≤ F.length - 37 := by
  obtain ⟨_,_,no,⟨P,e,v,b,_,w⟩,_⟩ := st
  have miss : Bundle.Stage.gain P 1 = 0 ∨ Bundle.Stage.gain P 2 = 0 := by
    apply Classical.byContradiction;intro d
    apply no;intro i h
    apply Classical.byContradiction;intro nh
    have s : i ∈ positions := by rcases h with rfl|rfl <;> decide
    have z : Bundle.W P i = 0 := by
      rw [Bundle.W,e];exact Bridge.missing p s nh
    have t := (Bundle.Stage.gainBound v s).2.2.2.mpr (.inr z)
    apply d;rcases h with rfl|rfl
    · exact .inl t
    exact .inr t
  have a := Bundle.Stage.clean567 v (by omega) miss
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

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
