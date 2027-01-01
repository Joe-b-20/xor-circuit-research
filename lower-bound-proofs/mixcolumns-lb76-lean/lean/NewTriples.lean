import CheckedMasks

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
noncomputable section
open Classical
variable {F : Plan}

theorem bill056 (p : Valid F) :
    49 + Joint.paid F.root 0 + Joint.paid F.root 5 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 7 := by
  have b : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have d : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  have a : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have e : gain F 6 ≤ Joint.paid F.root 6 := (charge p (i:=6) (by decide)).1
  have c := (midCost p).1
  have k := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b c d
  omega

theorem bill067 (p : Valid F) (h : totalCost F ≤ 88) :
    50 + Joint.paid F.root 0 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 5 := by
  have b : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have a : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have c := (midCost p).1
  have d := (linkCost p (i:=5) (by decide)).1
  have k := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  have z : 50 ≤ blockCost F 2 + blockCost F 3 + blockCost F 5 +
      Joint.paid F.root 1 + Joint.paid F.root 7 := by
    by_cases w : feeds (W F 7)
    · have := (charge p (i:=7) (by decide)).2.1 w;omega
    obtain ⟨_,_,_,_,_,y,_,_,_,l⟩ := paidFacts p h
    have := (l w).1
    have := (linkCost p (i:=2) (by decide)).1
    by_cases f : 2 ≤ Joint.paid F.root 7
    · omega
    have r : late F 7 = 0 := by
      obtain ⟨l,_,_,_,_,t⟩ := stagePoints F 7
      have j : cost (W F 7) ≤ Joint.paid F.root 7 := entryPrice p.fr (by decide)
      omega
    obtain ⟨u,v,_⟩ := priceQuiet p h r
    omega
  simp [blockCost,unitCost] at z
  omega
end
end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem last056 (p : Valid F) (sub : affected F ⊆ [0,5,6]) : 79 ≤ F.length := by
  have s : [2,3,4,7] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 0 5 (by native_decide) (by native_decide)
  have b := Bundle.Stage.bill056 (validPlan p)
  change 49 + Joint.paid F 0 + Joint.paid F 5 ≤ kept F + _ + _ + _ + _ at b
  have d := MaskBound.bound05 p
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (5:Nat) ≠ 0),Nat.add_zero] at q
  omega

theorem paid067 (p : Valid F) (h : Saturated F) (sub : affected F ⊆ [0,6,7]) : 77 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have u := Core.minimumHere (r:=2) p h (by decide) e
  have y := Core.minimumHere (r:=3) p h (by decide) e
  have z := Core.minimumHere (r:=5) p h (by decide) e
  have b := Bundle.Stage.bill067 v (by omega)
  rw [a] at b
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [2,3,4,5] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 0 6 (by native_decide) (by native_decide)
  have d := MaskBound.bound06 p
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 0),Nat.add_zero] at q
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
