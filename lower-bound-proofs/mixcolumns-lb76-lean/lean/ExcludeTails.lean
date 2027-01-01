import FifthCap

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- Direct exclusions using the actual physical gates, with no assumption on
routed cost, optimality of the circuit, or the number of branches. -/
theorem excludeThreeTails (p : Routes.Valid F)
    (s : affected F ⊆ [0,3,5] ∨ affected F ⊆ [0,3,6] ∨ affected F ⊆ [0,3,7]) :
    78 ≤ F.length := by
  rcases s with t|t|t
  · exact Fifth.tail035plus p (cleanOf F (by decide : [2,6,7] ⊆ positions) t (by decide))
  · exact Six.tail036 p (cleanOf F (by decide : [2,5,7] ⊆ positions) t (by decide))
  have := price037 p (cleanOf F (by decide : [2,5,6] ⊆ positions) t (by decide))
  omega

theorem noThreeTails (p : Routes.Valid F) (l : F.length ≤ 77) :
    ¬affected F ⊆ [0,3,5] ∧ ¬affected F ⊆ [0,3,6] ∧ ¬affected F ⊆ [0,3,7] := by
  exact ⟨fun t => by have := excludeThreeTails p (.inl t);omega,
    fun t => by have := excludeThreeTails p (.inr (.inl t));omega,
    fun t => by have := excludeThreeTails p (.inr (.inr t));omega⟩
#print axioms excludeThreeTails
end
end MC.Cut.Strip.Fold.Triad.TwoGap
