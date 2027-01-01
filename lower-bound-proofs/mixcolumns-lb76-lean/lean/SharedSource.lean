import MixedViews
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

private theorem reachesSide :
    ((usesAt F g).any fun i => side whole B (block i)) ↔
      val g ∉ stage F ∧ reaches F B (val g) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,m,y⟩
    have h : sees F (block i) g := seenPlace.mpr ⟨_,m,rfl⟩
    obtain ⟨n,j,s,e,u⟩ := of_decide_eq_true h
    exact ⟨n,j,s,by rw [beq_iff_eq.mp e];exact (Bool.and_eq_true_iff.mp y).2,u⟩
  rintro ⟨n,i,s,y,h⟩
  have a : sees F (block i) g := decide_eq_true ⟨n,i,s,by simp,h⟩
  obtain ⟨j,m,e⟩ := seenPlace.mp a
  exact ⟨j,m,by rw [e];simp [side,whole,y]⟩

/-- A gate crosses the cut exactly when its nonstage value reaches an
output on each side, even if some of the paths cancel. -/
theorem acrossIff :
    across F whole B g ↔ val g ∉ stage F ∧ reaches F B (val g) ∧
      reaches F (complement B) (val g) := by
  rw [across,Bool.and_eq_true,reachesSide,reachesSide]
  exact ⟨fun q => ⟨q.1.1,q.1.2,q.2.2⟩,fun q => ⟨⟨q.1,q.2.1⟩,q.1,q.2.2⟩⟩

theorem remnantReaches (p : Least F) (m : g ∈ remnant F B) :
    reaches F B (val g) := by
  obtain ⟨mg,h⟩ := List.mem_filter.mp m
  have n : ¬(val g ∈ stage F ∨ reaches F (complement B) (val g)) := by
    intro y
    have z : wanted F (complement B) g := decide_eq_true y
    change (!wanted F (complement B) g) = true at h
    simp [z] at h
  obtain ⟨r,_,w⟩ := (noWaste p mg).resolve_left (fun q => n (.inl q))
  obtain ⟨_,i,s,_,path⟩ := of_decide_eq_true w
  by_cases eq : B (block i)
  · exact ⟨i,s,eq,path⟩
  exact (n (.inr ⟨i,s,by simp [complement,eq],path⟩)).elim

/-- A nonstage wire available free from the opposite side and read by
a retained gate is the value of a gate reaching both sides. -/
theorem sharedSource (p : Least F) (B : Nat → Bool) (x : Mask) (m : x ∈ free F B)
    (a : ∃ g ∈ remnant F B, x = g.1 ∨ x = g.2) (u : x ∉ 0 :: stage F) :
    ∃ g ∈ F, val g = x ∧ across F whole B g := by
  have n : x ∉ stage F := fun h => u (List.mem_cons_of_mem _ h)
  have r : reaches F B x := by
    obtain ⟨g,t,w⟩ := a
    have z := follow (List.mem_filter.mp t).1 (remnantReaches p t)
    rcases w with rfl|rfl
    · exact z.1
    exact z.2
  rcases List.mem_append.mp m with d|d
  · obtain ⟨g,o,rfl⟩ := List.mem_map.mp d
    obtain ⟨mg,w⟩ := List.mem_filter.mp o
    exact ⟨g,mg,rfl,acrossIff.mpr ⟨n,r,(of_decide_eq_true w).resolve_left n⟩⟩
  rcases List.mem_cons.mp d with rfl|d
  · exact (u List.mem_cons_self).elim
  exact (n ((stageInfo p.valid.fr).1 d)).elim

private theorem sourceDistinct (fr : Fresh F) (wf : wellFormed F) (mg : g ∈ F) :
    val g ≠ g.1 ∧ val g ≠ g.2 := by
  induction F with
  | nil => contradiction
  | cons k F ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    rcases List.mem_cons.mp mg with rfl|m
    · exact ⟨fun e => fr.1 (e.symm ▸ a),fun e => fr.1 (e.symm ▸ b)⟩
    exact ih fr.2 w m

/-- Any nonstage parent of a crossing gate is itself a distinct crossing gate. -/
theorem acrossParent (p : Valid F) (m : g ∈ F) (c : across F whole B g)
    (d : x = g.1 ∨ x = g.2) (n : x ∉ stage F) :
    ∃ h ∈ F, val h = x ∧ across F whole B h ∧ h ≠ g := by
  obtain ⟨_,l,r⟩ := acrossIff.mp c
  have z : x ∈ wires F ∧ reaches F B x ∧ reaches F (complement B) x ∧ val g ≠ x := by
    have k := sourceDistinct p.fr p.ok.1 m
    rcases d with rfl|rfl
    · exact ⟨(Flow.parents p m).1,(follow m l).1,(follow m r).1,k.1⟩
    exact ⟨(Flow.parents p m).2,(follow m l).2,(follow m r).2,k.2⟩
  have k := (List.mem_append.mp z.1).resolve_right (fun a => n ((stageInfo p.fr).1 a))
  obtain ⟨h,t,e⟩ := List.mem_map.mp k
  refine ⟨h,t,e,acrossIff.mpr ?_,fun eq => z.2.2.2 (eq ▸ e)⟩
  rw [e];exact ⟨n,z.2.1,z.2.2.1⟩

theorem uniqueAcrossParents (p : Valid F) (m : g ∈ F) (c : across F whole B g)
    (only : ∀ h ∈ F, across F whole B h → h = g) :
    g.1 ∈ stage F ∧ g.2 ∈ stage F := by
  have arg (x : Mask) (d : x = g.1 ∨ x = g.2) : x ∈ stage F := by
    apply Classical.byContradiction;intro n
    obtain ⟨h,t,_,k,ne⟩ := acrossParent p m c d n
    exact ne (only h t k)
  exact ⟨arg _ (.inl rfl),arg _ (.inr rfl)⟩

theorem singleAcrossParents (p : Valid F) (m : g ∈ F) (c : across F whole B g)
    (cap : (F.filter (across F whole B)).length ≤ 1) :
    g.1 ∈ stage F ∧ g.2 ∈ stage F := by
  apply uniqueAcrossParents p m c
  intro h t z
  apply Classical.byContradiction;intro ne
  have e : 2 ≤ (F.filter (across F whole B)).length :=
    subLen (xs:=[h,g]) (by simp [ne]) (by
      intro a d; simp at d
      rcases d with rfl|rfl
      · exact List.mem_filter.mpr ⟨t,z⟩
      exact List.mem_filter.mpr ⟨m,c⟩)
  omega

end
end MC.Cut.Strip.Fold.Triad.Core
