import NibExchange

namespace MC.Cut.Strip.Fold.Triad.TwoGap

variable {α : Type} [DecidableEq α] {L Ω : List α} {φ : α → Nib} {a g : α}

/-- Independence of the labels makes erasure commute with the labeling
map, even when that map is not globally injective. -/
theorem nibMapErase (nd : (nibSums (L.map φ)).Nodup) (ma : a ∈ L) :
    (L.erase a).map φ = (L.map φ).erase (φ a) := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases e : x = a
    · subst x
      rw [List.erase_cons_head,List.map_cons,List.erase_cons_head]
    have m := (List.mem_cons.mp ma).resolve_left (Ne.symm e)
    rw [List.map_cons,independentConsNib] at nd
    have ne : φ x ≠ φ a := fun j => nd.1 (j.symm ▸ nibIncl (List.mem_map_of_mem m))
    rw [List.erase_cons_tail (by simpa using e),List.map_cons,List.map_cons,
      List.erase_cons_tail (by simpa using ne),ih nd.2 m]

/-- Replacing an element by any gate carrying its coefficient preserves
independence. The permutation keeps track of both multisets of gates. -/
theorem gateExchange (sub : L ⊆ Ω) (nd : (nibSums (L.map φ)).Nodup)
    (u : L.Nodup) (ma : a ∈ L) (mg : g ∈ Ω) (h : nibChi (L.map φ) (φ a) (φ g)) :
    ∃ J : List α, J ⊆ Ω ∧ (nibSums (J.map φ)).Nodup ∧ J.Nodup ∧
      (g :: L).Perm (a :: J) := by
  refine ⟨g :: L.erase a,List.cons_subset.mpr ⟨mg,List.Subset.trans List.erase_subset sub⟩,
    ?_,?_,((List.perm_cons_erase ma).cons g).trans (List.Perm.swap a g _)⟩
  · rw [List.map_cons,nibMapErase nd ma]
    exact nibExchange nd h
  apply List.nodup_cons.mpr
  refine ⟨?_,u.erase _⟩
  intro m
  apply nibChiTrue.mp h
  rw [←nibMapErase nd ma]
  exact nibIncl (List.mem_map_of_mem m)

end MC.Cut.Strip.Fold.Triad.TwoGap
