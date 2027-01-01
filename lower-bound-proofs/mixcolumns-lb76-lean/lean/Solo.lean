import QuietPair96

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {g : Gate} {i : Nat} {x : Mask}

private theorem usedNonzero2567 (p : Valid F) (s : i ∈ [2,5,6,7])
    (used : usedAt F i x) : x ≠ 0 := by
  have pos : i ∈ positions := (by decide : [2,5,6,7] ⊆ positions) s
  have route : path F i x := (of_decide_eq_true used).resolve_right (by
    intro q
    have := q.1
    simp at s
    omega)
  obtain ⟨y,my,k⟩ := route
  intro z
  have v : ∀ a ∈ positions, (0:Mask) ∉ primary (col a) := by native_decide
  obtain ⟨h,m,d,_⟩ := Lens.childPath k (fun e => v i pos (by rwa [←z,e]))
  obtain ⟨l,r⟩ := Core.inputsNonzero p.ok.1 p.fr m
  rcases d with a|a
  · exact l (a.symm.trans z)
  exact r (a.symm.trans z)

private theorem stageMask (p : Valid F) (M : Mask)
    (whole : ∀ j ∈ positions, stripe j &&& M = stripe j ∨ stripe j &&& M = 0)
    (m : x ∈ stage F) (nz : x &&& M ≠ 0) : x &&& M = x := by
  obtain ⟨j,s,v⟩ := Lens.someLane (x:=x) (fun n => nz (by simp [n]))
  have t := (stageInfo p.fr).2.2.1 _ m j s v
  unfold localTo at t
  rcases whole j s with h|h <;> bv_decide

/-- Any cancellation on whole stripes outside the route window is a
collision at that block. A single channel with no fork has one such gate,
and its entire off-window operand is the imported stage value. -/
theorem uniqueByMask2567 (p : Valid F) (i : Nat) (s : i ∈ [2,5,6,7])
    (m : i ∈ affected F) (z : i ∉ branchBlocks F) (M : Mask)
    (apart : Lens.window i &&& M = 0)
    (whole : ∀ j ∈ positions, stripe j &&& M = stripe j ∨ stripe j &&& M = 0) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F i (val g) → val g &&& M = 0 →
      (g.1 &&& M ≠ 0 ∨ g.2 &&& M ≠ 0) →
      g = d ∧ (g.1 &&& ~~~(Lens.window i)) ∈ stage F := by
  have pos : i ∈ positions := (by decide : [2,5,6,7] ⊆ positions) s
  have bl : block i = i := by simp at s;rcases s with rfl|rfl|rfl|rfl <;> decide
  have nd : ¬dropHigh i := by simp at s;rcases s with rfl|rfl|rfl|rfl <;> decide
  have h : ¬(¬Single F (atBlock i) ∨ Forked F i) := fun q =>
    z (List.mem_filter.mpr ⟨m,decide_eq_true q⟩)
  obtain ⟨T,j,a,k,b,q⟩ : Single F (atBlock i) := Classical.byContradiction fun n => h (.inl n)
  obtain ⟨d,_,_,_,ld,_,_,_,w⟩ := singleExit p q (fun n => h (.inr n))
  refine ⟨d.2,?_⟩
  intro g mg use off non
  have eq : g.1 &&& M = g.2 &&& M := by unfold val at off;bv_decide
  have hit : g.1 &&& M ≠ 0 := by rw [←eq] at non;exact non.elim id id
  have ns : val g ∉ stage F := by
    intro mem
    obtain ⟨u,v⟩ := (stageInfo p.fr).2.2.2.1 g mg mem
    have ai := stageMask p M whole u hit
    have bi := stageMask p M whole v (by rw [←eq];exact hit)
    apply usedNonzero2567 p s use
    unfold val
    bv_decide
  have charge := Lens.charged (g:=g) pos use ns
  rw [place,if_neg (by simp [nd])] at charge
  obtain ⟨t,bit⟩ := Trail.bitOf hit
  have second : (g.2 &&& M).getLsbD t := by rw [←eq];exact bit
  simp only [BitVec.getLsbD_and,Bool.and_eq_true] at bit second
  have away : awayAt i t := by
    have v := congrArg (fun x : Mask => x.getLsbD t) apart
    simpa [bit.2,awayAt] using v
  have coll : (i,g) ∈ collide F i t := List.mem_filter.mpr
    ⟨localMem.mpr ⟨mg,charge,bl,away⟩,Bool.and_eq_true_iff.mpr ⟨bit.1,second.1⟩⟩
  have same := w _ _ coll
  subst d
  refine ⟨rfl,?_⟩
  change Flow.rest i g.1 = T at ld
  rw [show g.1 &&& ~~~(Lens.window i) = Flow.rest i g.1 by unfold Flow.rest seeAt;bv_decide,ld]
  exact q.base

theorem uniqueByMask256 (p : Valid F) (i : Nat) (s : i ∈ [2,5,6])
    (m : i ∈ affected F) (z : i ∉ branchBlocks F) (M : Mask)
    (apart : Lens.window i &&& M = 0)
    (whole : ∀ j ∈ positions, stripe j &&& M = stripe j ∨ stripe j &&& M = 0) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F i (val g) → val g &&& M = 0 →
      (g.1 &&& M ≠ 0 ∨ g.2 &&& M ≠ 0) →
      g = d ∧ (g.1 &&& ~~~(Lens.window i)) ∈ stage F := by
  exact uniqueByMask2567 p i ((by decide : [2,5,6] ⊆ [2,5,6,7]) s) m z M apart whole

theorem uniqueByMask (p : Valid F) (i : Nat) (s : i ∈ [5,6])
    (m : i ∈ affected F) (z : i ∉ branchBlocks F) (M : Mask)
    (apart : Lens.window i &&& M = 0)
    (whole : ∀ j ∈ positions, stripe j &&& M = stripe j ∨ stripe j &&& M = 0) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F i (val g) → val g &&& M = 0 →
      (g.1 &&& M ≠ 0 ∨ g.2 &&& M ≠ 0) →
      g = d ∧ (g.1 &&& ~~~(Lens.window i)) ∈ stage F := by
  exact uniqueByMask256 p i (List.mem_cons_of_mem _ s) m z M apart whole

theorem uniqueVisible (p : Valid F) (i : Nat) (s : i ∈ [5,6])
    (m : i ∈ affected F) (z : i ∉ branchBlocks F) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F i (val g) → Triple.quiet (val g) →
      seeAt i (val g) = val g → (seeAt i g.1 ≠ g.1 ∨ seeAt i g.2 ≠ g.2) →
      g = d ∧ (g.1 &&& ~~~(Lens.window i)) ∈ stage F := by
  obtain ⟨d,w⟩ := uniqueByMask p i s m z (~~~(Lens.window i)) (by bv_decide) (by
    simp at s
    rcases s with rfl|rfl <;> native_decide)
  refine ⟨d,?_⟩
  intro g mg use _ t a
  unfold seeAt at t a
  exact w g mg use (by bv_decide) (by bv_decide)

theorem uniqueQuiet (p : Valid F) (i : Nat) (s : i ∈ [5,6])
    (m : i ∈ affected F) (z : i ∉ branchBlocks F) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F i (val g) → Triple.quiet (val g) →
      (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) → g = d := by
  obtain ⟨d,w⟩ := uniqueByMask p i s m z (stripe 0 ||| stripe 3 ||| stripe 7)
    (by simp at s;rcases s with rfl|rfl <;> decide) (by native_decide)
  refine ⟨d,?_⟩
  intro g mg use quiet non
  have eq (x : Mask) : Triple.quiet x ↔ x &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
      bne_eq_false_iff_eq,beq_iff_eq]
    bv_decide
  exact (w g mg use ((eq _).mp quiet) (non.imp
    (fun h t => h ((eq _).mpr t)) (fun h t => h ((eq _).mpr t)))).1

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
