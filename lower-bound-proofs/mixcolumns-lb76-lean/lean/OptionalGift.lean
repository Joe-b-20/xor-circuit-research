import GiftNine
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}
theorem saturatedClean (p : Valid F) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) :
    pressure F + (bank F).length + 37 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have lo := (Bundle.Stage.floor036parts v (by omega)).2.1
  have x6 := (Bundle.Stage.shape88 v (by omega)).six_lo
  have x7 := (Bundle.Stage.shape88 v (by omega)).seven_lo
  have z := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 5 (by decide)
  have w := e 6 (by decide)
  have y := e 7 (by decide)
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have q := LastPressure.limit p (by decide) (by decide) c 2 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at lo x6 x7
  have u : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + spareCount F [5,6,7] 2 := by
    unfold bank spare Joint.paid spareCount
    simp only [List.length_map,List.length_append]
  omega

theorem unbranchedCost (p : Routes.Valid F) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F) :
    68 + (F.filter Triple.helper).length ≤ F.length := by
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have u := saturatedClean p h s
  have := fourForFree p c m z
  unfold LastPressure.pressure at u
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  omega

theorem unbranchedNine (p : Routes.Valid F) (l : F.length ≤ 77) (q : routedCost F = 95)
    (s : affected F = [0,2,3]) (z : 2 ∉ branchBlocks F) : (F.filter Triple.helper).length ≤ 9 := by
  rcases (edge95 p l q).2.2 with ⟨_,v,_⟩ | u
  · have := unbranchedCost p v (by rw [s];decide) (by simp [s]) z
    omega
  exact straightNine p l q u.2.1
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
