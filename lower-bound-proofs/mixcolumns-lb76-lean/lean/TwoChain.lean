import OneGain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

theorem acrossNonzero (p : Valid F) (c : across F whole B g) : val g ≠ 0 := by
  obtain ⟨i,s,_⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp c).1
  exact Flow.nonzero p s

/-- A nonstage parent within a two-gate cut forces the first gate to be
    built from stage values and the second to read exactly one stage value. -/
theorem chainTwo (p : Least F) (b : bridges F B ≤ 2) (m : g ∈ F)
    (c : across F whole B g) (n : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F)) :
    ∃ h ∈ F, across F whole B h ∧ h ≠ g ∧ h.1 ∈ stage F ∧ h.2 ∈ stage F ∧
      (∃ x ∈ stage F, (g.1 = val h ∧ g.2 = x) ∨ (g.2 = val h ∧ g.1 = x)) ∧
      (∀ j ∈ F, across F whole B j → j = g ∨ j = h) := by
  obtain ⟨y,u,d⟩ : ∃ y, (y = g.1 ∨ y = g.2) ∧ y ∉ stage F := by
    by_cases l : g.1 ∈ stage F
    · exact ⟨g.2,.inr rfl,fun r => n ⟨l,r⟩⟩
    exact ⟨g.1,.inl rfl,l⟩
  obtain ⟨h,t,e,a,k⟩ := acrossParent p.valid m c u d
  have child : Flow.Child h g := by unfold Flow.Child;rw [e];exact u
  have pair (j) (q : j ∈ F) (v : across F whole B j) : j = g ∨ j = h := by
    apply Classical.byContradiction;intro ne
    have jg : j ≠ g := fun i => ne (.inl i)
    have jh : j ≠ h := fun i => ne (.inr i)
    have w : 3 ≤ bridges F B :=
      subLen (xs:=[j,h,g]) (by simp [jg,jh,k]) (by
        intro z l;simp at l
        rcases l with rfl|rfl|rfl
        · exact List.mem_filter.mpr ⟨q,v⟩
        · exact List.mem_filter.mpr ⟨t,a⟩
        exact List.mem_filter.mpr ⟨m,c⟩)
    omega
  have base (z : Mask) (f : z = h.1 ∨ z = h.2) : z ∈ stage F := by
    apply Classical.byContradiction;intro no
    obtain ⟨j,q,o,v,ne⟩ := acrossParent p.valid t a f no
    have eq := (pair j q v).resolve_right ne
    subst j
    exact Flow.noCycle p.valid t m child (by unfold Flow.Child;rw [o];exact f)
  have arg (z : Mask) (f : z = g.1 ∨ z = g.2) (ne : z ≠ val h) : z ∈ stage F := by
    apply Classical.byContradiction;intro no
    obtain ⟨j,q,o,v,nh⟩ := acrossParent p.valid m c f no
    have eq := (pair j q v).resolve_left nh
    subst j
    exact ne o.symm
  have neq : g.1 ≠ g.2 := by
    intro s
    apply acrossNonzero p.valid c
    simp [val,s]
  refine ⟨h,t,a,k,base _ (.inl rfl),base _ (.inr rfl),?_,pair⟩
  rcases child with l|r
  · exact ⟨g.2,arg _ (.inr rfl) (fun w => neq (l.symm.trans w.symm)),.inl ⟨l.symm,rfl⟩⟩
  exact ⟨g.1,arg _ (.inl rfl) (fun w => neq (w.trans r)),.inr ⟨r.symm,rfl⟩⟩

/-- Any maximal shared gate must feed the selected side immediately
    or be one of the selected targets. -/
theorem topOfCut (p : Least F) (m : g ∈ F) (c : across F whole B g)
    (n : ∀ j ∈ F, across F whole B j → val g ≠ j.1 ∧ val g ≠ j.2) :
    port F B (val g) ∨ target B (val g) := by
  obtain ⟨k,⟨i,s,b,x,u,l⟩,a⟩ := acrossIff.mp c
  by_cases e : val g = x
  · right;exact ⟨i,s,b,e.symm ▸ u⟩
  obtain ⟨j,t,v,q⟩ := Lens.childPath l e
  have w : val j ∉ stage F := by
    intro z
    have f := (stageInfo p.valid.fr).2.2.2.1 j t z
    exact k (v.elim (fun h => h.symm ▸ f.1) (fun h => h.symm ▸ f.2))
  have y : ¬ reaches F (complement B) (val j) := by
    intro d
    have h := n j t (acrossIff.mpr ⟨w,⟨i,s,b,x,u,q⟩,d⟩)
    exact v.elim h.1 h.2
  have o : g ∈ outside F B := List.mem_filter.mpr ⟨m,decide_eq_true (.inr a)⟩
  have r : j ∈ remnant F B := List.mem_filter.mpr ⟨t,by
    change (!decide (val j ∈ stage F ∨ reaches F (complement B) (val j))) = true
    simp [w,y]⟩
  exact .inl ⟨List.mem_append.mpr (.inl (List.mem_map_of_mem o)),j,r,v⟩

#print axioms chainTwo
#print axioms topOfCut
end
end MC.Cut.Strip.Fold.Triad.Core
