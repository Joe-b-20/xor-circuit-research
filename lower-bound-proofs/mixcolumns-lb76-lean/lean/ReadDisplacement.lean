import ReadDP

namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open TwoHoles
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {T U D : List Nib} {r : Nib} {x : Mask} {L : List (Nib × Mask)}

private theorem viableOf (f : Nat → Bool) (sub : U ⊆ D)
    (eq : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) = affectedRead r f i)
    (ok : (axes8.filter fun i => !U.contains (TwoHoles.reads (atBit L i))).length ≤ 1 ∨
     ∃ (u s : Nib), Exterior.single u ∧ s ∈ U ∧ s &&& u = 0 ∧
       ∀ i ∈ axes8, (TwoHoles.reads (atBit L i) ^^^ (if u &&& columnSig i = 0 then 0 else s)) ∈ U) :
    viable r f D := by
  apply Bool.or_eq_true_iff.mpr
  rcases ok with j|⟨u,s,k,m,v,y⟩
  · left;apply decide_eq_true
    have nd : (axes8.filter fun i => !D.contains (affectedRead r f i)).Nodup :=
      List.filter_sublist.nodup (by decide)
    apply Nat.le_trans _ j
    apply subLen nd
    intro i mi
    obtain ⟨a,b⟩ := List.mem_filter.mp mi
    have n : affectedRead r f i ∉ D := by simpa using b
    have u : affectedRead r f i ∉ U := fun h => n (sub h)
    exact List.mem_filter.mpr ⟨a,by simpa [eq i a] using u⟩
  right
  have ks : u ∈ [1,2,4,8] := by simpa [Exterior.single] using k
  refine List.any_eq_true.mpr ⟨u,ks,List.any_eq_true.mpr ⟨s,sub m,
    Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr v,List.all_eq_true.mpr ?_⟩⟩⟩
  intro i mi
  apply List.contains_iff_mem.mpr
  rw [←eq i mi]
  exact sub (y i mi)

/-- Necessary displacement restrictions when one additional entry or
one auxiliary gate is available and there is one correction slot. -/
theorem oneDisplacement (p : Reach T U) (h : r ∈ U)
    (eq : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) =
      if x.getLsbD i then columnSig i ^^^ r else columnSig i)
    (ok : (axes8.filter fun i => !U.contains (TwoHoles.reads (atBit L i))).length ≤ 1 ∨
     ∃ (u s : Nib), Exterior.single u ∧ s ∈ U ∧ s &&& u = 0 ∧
       ∀ i ∈ axes8, (TwoHoles.reads (atBit L i) ^^^ (if u &&& columnSig i = 0 then 0 else s)) ∈ U) :
    permitted r (nib 2 x) ((axes 1).filter x.getLsbD).length ((axes 2).filter x.getLsbD).length := by
  let q := sample (x.getLsbD 1) (x.getLsbD 9) (x.getLsbD 17) (x.getLsbD 25)
    (x.getLsbD 2) (x.getLsbD 10) (x.getLsbD 18) (x.getLsbD 26)
  have e : ∀ i ∈ axes8, q i = x.getLsbD i := by
    intro i hi
    simp only [axes8,axes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> rfl
  obtain ⟨V,mem,s⟩ := extend p
  have v : viable r q V := viableOf q s (by
    intro i mi
    rw [eq i mi,affectedRead,e i mi]) ok
  have w : permitted r (displacement2 q) ((axes 1).filter q).length ((axes 2).filter q).length := by
    apply Or.resolve_right (coverageCheck r (x.getLsbD 1) (x.getLsbD 9) (x.getLsbD 17) (x.getLsbD 25)
      (x.getLsbD 2) (x.getLsbD 10) (x.getLsbD 18) (x.getLsbD 26))
    intro z
    have a : (!V.contains r || !viable r q V) = true := List.all_eq_true.mp z _ mem
    simp [s h,v] at a
  rw [List.filter_congr (show ∀ i ∈ axes 1, q i = x.getLsbD i from
      fun i hi => e i (List.mem_append_left _ hi)),
    List.filter_congr (show ∀ i ∈ axes 2, q i = x.getLsbD i from
      fun i hi => e i (List.mem_append_right _ hi))] at w
  exact w

#print axioms oneDisplacement
end MC.Cut.Strip.Fold.Triad.Exterior.Palette.Spare
