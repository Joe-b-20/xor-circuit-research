import RankRise
import FiveShapes
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

open TwoHoles LastPressure
theorem sharp023 (p : Valid F) (l : F.length ≤ 77) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) :
    F.length = 77 ∧ TwoHoles.fees F = 12 ∧ (F.filter Triple.helper).length = 10 ∧
    (F.filter Triple.terminal).length = 16 ∧ Joint.paid F 1 = 1 ∧ Joint.paid F 2 = 1 ∧
    spareCount F [5,6,7] 2 = 0 := by
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have q := saturatedClean p h s
  have t : 12 ≤ TwoHoles.fees F := by
    apply Nat.le_of_not_gt
    intro m
    have := fourAtEleven p c (by omega)
    have := joint37 p
    omega
  obtain ⟨A,a,v,u,_⟩ := h.1
  obtain ⟨x,y,_⟩ := Bundle.Stage.paidFacts v (by omega)
  rw [a] at x y
  have bankeq : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + spareCount F [5,6,7] 2 := by
    unfold TwoHoles.bank TwoHoles.spare Joint.paid spareCount
    simp only [List.length_map,List.length_append]
  have := jointTen p
  have := Triple.sixteen p
  have := Triple.extraCost F
  unfold TwoHoles.fees at *
  unfold LastPressure.pressure at q
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
