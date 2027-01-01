import SeventhCount
import SeventhHigh
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
theorem joint42 (p : Routes.Valid F) (h : 1 ≤ Joint.paid F 7) :
    42 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have := counts F
  have := fourteen p
  have := fiveHigh p h
  have := Triple.sevenHelpers p
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

theorem no037 (p : Routes.Valid F) (h : Saturated F) (l : F.length ≤ 76)
    (s : affected F ⊆ [0,3,7]) : False := by
  have c := cleanOf F (by decide : [2,5,6] ⊆ positions) s (by decide)
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k : 35 ≤ Bundle.Stage.blockCost P 2 + Bundle.Stage.blockCost P 5 +
      Bundle.Stage.blockCost P 6 + Joint.paid P.root 1 + Joint.paid P.root 4 ∧
      1 ≤ Joint.paid P.root 7 := by
    open Bundle.Stage in
      have u := (shape88 v (by omega)).six_lo
      have b := (priceLeft v (by omega)).2.1
      have j : gain P 1 ≤ Joint.paid P.root 1 := (charge v (i:=1) (by decide)).1
      have m := (floor036parts v (by omega)).2.1
      have d := (priceLeft v (by omega)).2.2.2
      exact ⟨by omega,d⟩
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 2 (by decide)
  have x := e 5 (by decide)
  have y := e 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u x y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have := joint42 p k.2
  have := physicalBound p c
  omega

#print axioms no037
end
end MC.Cut.Strip.Fold.Triad.Seventh
