import StageUnique
import DenseCuts

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
noncomputable section
variable {F : Plan}

theorem seam (p : Valid F) (h : totalCost F ≤ 88) :
    4 ≤ Joint.paid F.root 2 + Joint.paid F.root 7 ∧
    4 ≤ Joint.paid F.root 5 + Joint.paid F.root 6 := by
  obtain ⟨_,a,_,b,c,d,_,_,_,e⟩ := paidFacts p h
  constructor
  · by_cases u : feeds (W F 7)
    · have := (charge p (i:=7) (by decide)).2.1 u;omega
    have := (e u).2;omega
  have t := (paidGains p h).2.2.2.2
  have := (gainBound p (i:=4) (by decide)).2.1
  have := (gainBound p (i:=5) (by decide)).2.1
  have := (gainBound p (i:=6) (by decide)).2.1
  by_cases u : 2 ≤ gain F 5
  · have := (charge p (i:=5) (by decide)).2.1 ((gainBound p (i:=5) (by decide)).2.2.1.mp (by omega))
    omega
  have := (charge p (i:=6) (by decide)).2.1 ((gainBound p (i:=6) (by decide)).2.2.1.mp (by omega))
  omega

theorem seamCost (p : Valid F) (h : totalCost F ≤ 88) :
    49 + Joint.paid F.root 0 + Joint.paid F.root 1 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 6 ∧
    46 + Joint.paid F.root 3 + Joint.paid F.root 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 7 := by
  obtain ⟨x,y,_,e⟩ := balanced p h
  obtain ⟨l,r⟩ := seam p h
  have a := (shape88 p h).seven_lo
  have b := (shape88 p h).seven_hi
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at e
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at e
  simp [blockCost,unitCost] at x y a b
  constructor <;> omega
end
end MC.Cut.Strip.Bundle.Stage
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
theorem minimumHere (p : Valid F) (h : Saturated F) (m : r ∈ blocks)
    (e : ∀ j ∈ blocks, amountIn j (Routes.size F) = guaranteed F j + amountIn j (Bundle.size P)) :
    amountIn r (Bundle.size P) ≤ amountIn r (Bundle.size (plan F)) := by
  have u := e r m
  have v := priceAt (h.2.1 r m) rfl (validPlan p)
  omega

theorem no027 (p : Valid F) (h : Saturated F) (sub : affected F ⊆ [0,2,7]) :
    78 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have u := minimumHere (r:=3) p h (by decide) e
  have y := minimumHere (r:=5) p h (by decide) e
  have z := minimumHere (r:=6) p h (by decide) e
  have b := (Bundle.Stage.seamCost v (by omega)).1
  rw [a] at b
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [3,4,5,6] ⊆ positions := by decide
  have q := Physical.physicalFamily p s (by decide) (Physical.cleanOf F s sub (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  have d := Multi.adjacent p (i:=0) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 0 = 25 by decide,show (0+1)%8=1 by decide] at d
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at q
  omega

theorem no356 (p : Valid F) (h : Saturated F) (sub : affected F ⊆ [3,5,6]) :
    78 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have u := minimumHere (r:=0) p h (by decide) e
  have y := minimumHere (r:=2) p h (by decide) e
  have z := minimumHere (r:=7) p h (by decide) e
  have b := (Bundle.Stage.seamCost v (by omega)).2
  rw [a] at b
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [0,1,2,7] ⊆ positions := by decide
  have q := Physical.physicalFamily p s (by decide) (Physical.cleanOf F s sub (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 3 4 (by native_decide) (by native_decide)
  have d := Multi.adjacent p (i:=3) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 3 = 28 by decide,show (3+1)%8=4 by decide] at d
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (4:Nat) ≠ 3),Nat.add_zero] at q
  omega
end
end MC.Cut.Strip.Fold.Triad.Core
