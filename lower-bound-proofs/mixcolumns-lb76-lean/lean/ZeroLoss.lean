import OutsideCost
namespace MC.Next
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 2700000
noncomputable section
variable {t : Bool} {gs : List Gate} {H : Word}

theorem costAtSeven : ∀ r ∈ List.range 4, ∀ u ∈ List.range 8,
    0 ≤ loss 7 r u ∧ (loss 7 r u = 0 → 3 ≤ r+u ∧ r+u ≤ 4 ∧ Five.price 7 u = pairCost u) := by
  decide +kernel

theorem atZero (wf : wellFormed gs) (fr : Fresh gs) (q : (absent t gs).length = 7)
    (sub : H ⊆ helpers t gs) :
    0 ≤ penalty t gs H ∧ (penalty t gs H = 0 →
      (∀ h ∈ H, 3 ≤ degree t gs h ∧ degree t gs h ≤ 4) ∧
      Five.bill t gs H = ((usedPairs t gs H).length : Int)) := by
  induction H with
  | nil => simp [penalty,total,Five.bill,usedPairs]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    specialize ih s
    have a : rCount t gs h ≤ 3 := (repLimit wf fr m).1
    have b : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have c := costAtSeven (rCount t gs h) (List.mem_range.mpr (by omega))
      (uCount t gs h) (List.mem_range.mpr (by omega))
    have e : penalty t gs (h::H) = loss 7 (rCount t gs h) (uCount t gs h) + penalty t gs H := by
      unfold penalty;rw [total_cons,q]
    rw [e]
    refine ⟨by omega,?_⟩
    intro z
    obtain ⟨l,r,k⟩ := c.2 (by omega)
    obtain ⟨v,w⟩ := ih.2 (by omega)
    refine ⟨?_,?_⟩
    · intro x i
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨l,r⟩
      exact v _ i
    simp only [Five.bill,total_cons,usedPairs,List.flatMap_cons,List.length_append,
      orderSize,Int.natCast_add,q] at w ⊢
    rw [k,w];rfl

theorem noDark (ok : Run t gs) (fr : Fresh gs)
    (q : (absent t gs).length = 7)
    (good : ∀ h ∈ helpers t gs, 3 ≤ degree t gs h ∧ degree t gs h ≤ 4)
    (limit : vacancies t gs ≤ 6) (z : slack t gs = 0) :
    stat t gs dark = 0 := by
  have none (h) (m : h ∈ helpers t gs) : rCount t gs h ≠ 0 := by
    intro r
    obtain ⟨L,p⟩ := splitFloor ok fr m (fun _ i => (good _ i).1) r
    have a := good h m
    unfold degree at a
    have k := outsideSize t gs h
    have j := countCross (k:=2) fr p (by omega)
    omega
  unfold stat
  suffices ∀ H : Word, H ⊆ helpers t gs → total t gs H dark = 0 from this _ (List.Subset.refl _)
  intro H s
  induction H with
  | nil => rfl
  | cons h H ih =>
    obtain ⟨i,k⟩ := List.cons_subset.mp s
    rw [total_cons,ih k,dark,if_neg (none _ i),Int.add_zero]
end
#print axioms MC.Next.noDark
end MC.Next
