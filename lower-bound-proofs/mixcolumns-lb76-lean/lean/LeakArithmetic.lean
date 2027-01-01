import DualMix
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

def Blend (F : List Gate) (k : Bool) := ∃ g, blended F k g

/-- At least five charges are already committed between stripes four
and five, with one more charge for regular outputs or their exception.
The two disjoint kinds of mixing cost one each on top of these. -/
theorem mixPrice (p : Valid F) (s : Plan88 F) (P : Prop) [Decidable P]
    (absent : ¬P → ∀ g ∈ F, val g ∈ rows false → Triple.quiet g.1 ∧ Triple.quiet g.2) :
    6 + (if Blend F false then 1 else 0) + (if Blend F true then 1 else 0) ≤
      Joint.paid F 5 + (F.filter (extra false)).length + (if P then 1 else 0) := by
  have pay : ∃ n, n ≤ Joint.paid F 4 ∧ n ≤ 3 ∧ 5 ≤ n + Joint.paid F 5 := by
    by_cases h : Joint.paid F 5 = 2
    · exact ⟨3,stageFour s h,by decide,by omega⟩
    obtain ⟨Q,rfl,t,e⟩ := s
    obtain ⟨_,_,a,b,_⟩ := Bundle.Stage.paidFacts t (Nat.le_of_eq e)
    exact ⟨2,a,by decide,by omega⟩
  obtain ⟨n,u,v,w⟩ := pay
  have cert (k : Bool) : decide (Blend F k) → ∃ g, blended F k g := of_decide_eq_true
  by_cases q : P
  · have d := stageMix p u v _ _ (cert false) (cert true)
    simp only [decide_eq_true_eq] at d
    rw [if_pos q]
    omega
  have d := mixBound p u v (absent q) _ _ (cert false) (cert true)
  simp only [decide_eq_true_eq] at d
  rw [if_neg q]
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
