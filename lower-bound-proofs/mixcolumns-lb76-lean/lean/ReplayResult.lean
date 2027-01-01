import ReplayParity
import ReplayDemand
import ReplayFour
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

/-- Applicable at all costs. Even if we can pay for an arbitrary
extension of the stage, the remaining demand must exceed the budget. -/
structure Obstruction (F : List Gate) : Prop where
  old : Ripple.Survivor F
  excess : ∀ G, readyList (0::stage F) G →
    F.length < kept F + (demand F G).length + G.length
  overlap : ∃ g ∈ F, ∃ i ∈ usesAt F g, ∃ j ∈ usesAt F g, i ≠ j ∧
    Need F (0::stage F) (val g) (seeAt i (val g)) ∧
    Need F (0::stage F) (val g) (seeAt j (val g))
  parityLaw : routedCost F ≤ 90 →
    ∃ T r, Exact F T r ∧
    ((∀ z ∈ limits F T, Clear z) →
      ∀ x ∈ (0:Mask)::stage F, Clear x → parity (limits F T) ^^^ x ∉ (0:Mask)::stage F) ∧
    (∀ t, T.getLsbD t → 4 < Echo.capacityAt r t → ¬splitWindows r t →
      F.length ≤ 86 + Routes.absent F →
      ∃ i ∈ positions, i ≠ 1 ∧ i ≠ 4 ∧ Common i (limits F T) ∧
        parity (limits F T) = stripe i ∧ Bare F i)
  low : routedCost F ≤ 90 → 82 + Routes.absent F ≤ F.length ∧ repeats F ≤ 8 ∧
    ∃ T r h k, Exact F T r ∧ TreeLaw F T h k ∧ (tips F).length ≤ 2 ∧
      (∃ x ∈ limits F T, x ∉ (0:Mask)::stage F) ∧
      (∀ t, T.getLsbD t → (¬splitWindows r t → 86 + Routes.absent F ≤ F.length) ∧
        ∀ A ∈ (0:Mask)::stage F, Safe F whole t A →
          ∃ x ∈ limits F T, x ^^^ A ∉ (0:Mask)::stage F) ∧
      (F.length < 85 + Routes.absent F → ∃ x y i j, PairCase F T r x y i j)
  small : F.length ≤ 81 → 91 ≤ routedCost F

theorem missingTip (q : Exact F T r) (l : F.length ≤ 87) :
    ∃ x ∈ limits F T, x ∉ (0:Mask)::stage F := by
  apply Classical.byContradiction;intro n
  have u : limits F T ⊆ (0:Mask)::stage F := fun x m =>
    Classical.byContradiction fun k => n ⟨x,m,k⟩
  have := tipPrice (t:=0) q q.valid.ok.1 q.valid.fr (List.Subset.refl _) u (by omega)
  omega

theorem strengthen (a : Ripple.Survivor F) (l : F.length ≤ 87) : Obstruction F := by
  have p := a.base.base.old.old.1.old.old.valid
  refine ⟨a,fun G w => Nat.lt_of_lt_of_le (by omega) (demandBound p w),
    unavoidable p l,?_,?_,?_⟩
  · intro v
    have := Lens.transfer p l
    obtain ⟨T,r,_,h,_,k,q,c,t⟩ := forest p v (by omega)
    refine ⟨T,r,q,fun u => parityBarrier q c t u l,?_⟩
    intro j w y a n
    obtain ⟨i,s,d,e,b⟩ := oneClearStripe q w y a
    exact ⟨i,s,d,e,b,fullParity q c t s d e b n⟩
  · intro v
    have := Lens.transfer p l
    obtain ⟨T,r,_,h,_,k,q,_,t⟩ := forest p v (by omega)
    have d := atMostTwo q t
    rw [limits,List.length_map] at d
    exact ⟨floor82 p v,repeatLimit p v,T,r,h,k,q,t,d,missingTip q l,
      fun _ w => ⟨exceptThree86 q t w,everyOffset q l w⟩,strictPair q t⟩
  intro h
  by_cases z : routedCost F ≤ 90
  · have := floor82 p z;omega
  omega

theorem reduction88 (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction F := by
  obtain ⟨F,l,a⟩ := Ripple.reduction88 h v
  exact ⟨F,l,strengthen a (by omega)⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Obstruction F := by
  constructor
  · rintro h ⟨F,a⟩
    exact Ripple.optimalIff88.mp h ⟨F,a.old⟩
  intro n
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,a⟩ := reduction88 h (by omega)
  exact n ⟨F,a⟩

end
end MC.Cut.Strip.Replay
