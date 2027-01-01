import ConeLaw

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F L : List Gate} {r : Nat} {I : Word}

/-- Project every gate, omitting gates with a zero operand or an already
available result. These omissions preserve every projected wire. -/
theorem viewRun (w : containsAll I L) (ρ : Mask → Mask)
    (linear : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (on : ∀ x ∈ I, ρ x ∈ I) :
    let H := (L.filter (fun g => decide (ρ g.1 ≠ 0 ∧ ρ g.2 ≠ 0 ∧ ρ (val g) ∉ I))).map
      (fun g => (ρ g.1,ρ g.2))
    containsAll I H ∧ ∀ x ∈ L.map val ++ I, ρ x ∈ H.map val ++ I := by
  induction L with
  | nil => exact ⟨True.intro,on⟩
  | cons g L ih =>
    obtain ⟨a,b,t⟩ := w
    obtain ⟨u,d⟩ := ih t
    have e : ρ (val g) = val (ρ g.1,ρ g.2) := linear _ _
    dsimp only
    rw [List.filter_cons]
    split
    · rw [List.map_cons]
      refine ⟨⟨d _ a,d _ b,u⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|q
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (d x q)
    rename_i skip
    refine ⟨u,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|q
    · by_cases z : ρ g.1 = 0
      · rw [e];simpa [val,z] using d _ b
      by_cases y : ρ g.2 = 0
      · rw [e];simpa [val,y] using d _ a
      exact List.mem_append.mpr (.inr (Classical.byContradiction (fun n =>
        skip (decide_eq_true ⟨z,y,n⟩))))
    exact d x q

theorem viewOffer (p : Valid F) (_s : r ∈ blocks) (ρ : Mask → Mask)
    (linear : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (on : ∀ x ∈ stage F, ρ x ∈ 0 :: stage F)
    (fix : ∀ i ∈ positions, block i = r → ∀ x ∈ primary (col i), ρ x = x) :
    Offer F r (((cone F r).filter (fun g =>
      decide (ρ g.1 ≠ 0 ∧ ρ g.2 ≠ 0 ∧ ρ (val g) ∉ (0 :: stage F)))).map
      (fun g => (ρ g.1,ρ g.2))) := by
  have z : ρ 0 = 0 := by simpa using linear 0 0
  have w := coneOK p r
  obtain ⟨a,b⟩ := viewRun w.1 ρ linear (by
    intro x m
    rcases List.mem_cons.mp m with rfl|h
    · exact List.mem_cons.mpr (.inl z)
    exact on x h)
  refine ⟨a,?_⟩
  intro i d e x m
  exact (fix i d e x m) ▸ (b x (w.2 i d e m))

/-- A mask retaining or deleting each stripe in full sends any stage
wire to itself or zero. -/
theorem maskStage (p : Valid F) (M : Mask)
    (full : ∀ i ∈ positions, stripe i &&& M = 0 ∨ stripe i &&& M = stripe i) :
    ∀ x ∈ stage F, x &&& M ∈ 0 :: stage F := by
  intro x m
  by_cases z : x = 0
  · simp [z]
  obtain ⟨i,s,a⟩ := Lens.someLane z
  have u := (stageInfo p.fr).2.2.1 x m i s a
  unfold localTo at u
  rcases full i s with h|h
  · exact List.mem_cons.mpr (.inl (by bv_decide))
  have e : x &&& M = x := by bv_decide
  rw [e]
  exact List.mem_cons_of_mem _ m

theorem maskOffer (p : Valid F) (s : r ∈ blocks) (M : Mask)
    (full : ∀ i ∈ positions, stripe i &&& M = 0 ∨ stripe i &&& M = stripe i)
    (fix : ∀ i ∈ positions, block i = r → ∀ x ∈ primary (col i), x &&& M = x) :
    Offer F r (((cone F r).filter (fun g =>
      decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0 ∧ val g &&& M ∉ (0 :: stage F)))).map
      (fun g => (g.1 &&& M,g.2 &&& M))) :=
  viewOffer p s (fun x => x &&& M) (by intro x y; bv_decide) (maskStage p M full) fix

end
end MC.Cut.Strip.Fold.Triad.Core
