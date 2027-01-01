import PortLive
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask}
variable {i : Nat} {D : Word} {Q : List Request}

/-- Additional nonzero tag patterns, outside the twelve nonzero
projections already on the input and output boundary. -/
def Additional (t : Bool) (U : Word) (i : Nat) (D : Word) :=
  D.Nodup ∧ D ⊆ U.map (project i).key ∧
  ∀ x ∈ D, x ≠ (project i).blank ∧ x ∉ (core (!t)).map (project i).key

theorem supplement (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8)
    (w : Additional t U i D) :
    D.length + 8 ≤ branchesAt (project i) t F tag := by
  have v := freshPatterns t r
  have nd : (D ++ patterns i).Nodup := by
    refine List.nodup_append.mpr ⟨w.1,v.1,?_⟩
    intro x a y b e
    subst y
    apply (w.2.2 x a).2
    change x ∈ (inputs ++ rows (!t)).map (project i).key
    rw [List.map_append]
    exact List.mem_append.mpr (.inr (v.2.1 b))
  have l : D ++ patterns i ⊆
      ((wires F).filter (bulk (project i) (demand t F tag))).map
        ((project i).key ∘ vector (demand t F tag)) := by
    intro x m
    have n : (primary (supply t F tag)).Nodup := by rw [inputsOf];exact wiresND p.fr
    have j := pairedPort n
    rw [inputsOf,tagsOf,balanced p eq,← eq] at j
    apply branch _ p eq
    · rw [← List.map_map,j,List.map_append]
      rcases List.mem_append.mp m with a|a
      · exact List.mem_append.mpr (.inl (w.2.1 a))
      exact List.mem_append.mpr (.inr (v.2.1 a))
    · rcases List.mem_append.mp m with a|a
      · exact (w.2.2 x a).1
      exact fun e => v.2.2.1 (e ▸ a)
    rcases List.mem_append.mp m with a|a
    · intro u
      apply (w.2.2 _ a).2
      change x ∈ (inputs ++ rows (!t)).map (project i).key
      rw [List.map_append];exact List.mem_append.mpr (.inl u)
    exact v.2.2.2 _ a
  have b := subLen nd l
  rw [List.length_map,List.length_append,(matrix t i (List.mem_range.mpr r)).2.2.1] at b
  exact b

theorem summed (p : Duality t F T U) (eq : U = F.map tag)
    (K : Nat → Word) (b : ∀ i, i < 8 → Additional t U i (K i)) :
    (positions.map (fun i => (K i).length)).sum +
      (positions.map (fun i => excess (project i) t F tag)).sum ≤ extraUses t F tag := by
  unfold extraUses
  suffices ∀ L : List Nat, (∀ i ∈ L, i < 8) →
      (L.map (fun i => (K i).length)).sum +
      (L.map (fun i => excess (project i) t F tag)).sum ≤ (L.map (branchCost t F tag)).sum
    from this positions (fun _ m => List.mem_range.mp m)
  intro L
  induction L with
  | nil => intro _;exact Nat.le_refl _
  | cons i L ih =>
    intro h
    have n := h i List.mem_cons_self
    have m := supplement p eq n (b i n)
    have j := ih (fun k u => h k (List.mem_cons_of_mem _ u))
    simp only [List.map_cons,List.sum_cons,branchCost] at j ⊢
    omega

/-- Distinct extra tag patterns, uses beyond two and independent
directions outside common inputs are charged together. -/
theorem necessary (p : Duality t F T U) (eq : U = F.map tag)
    (K : Nat → Word) (b : ∀ i, i < 8 → Additional t U i (K i))
    (m : Schedule t F tag Q) (h : F.length ≤ 87) :
    21 + (positions.map (fun i => (K i).length)).sum +
      (positions.map (fun i => excess (project i) t F tag)).sum +
      2*(Q.map charge).sum ≤ sharedCost U := by
  have := summed p eq K b
  have := global p eq Q m
  omega
#print axioms MC.Ports.necessary
end MC.Ports
