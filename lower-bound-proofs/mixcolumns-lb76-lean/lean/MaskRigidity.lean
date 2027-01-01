import CheckedMasks
namespace MC.Cut.Strip.Fold.Triad.MaskBound
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {F : List Gate} {x : Mask} {M : Mask} {i j n : Nat} {B : List Nat}

theorem exactKeys (p : Valid F) (h : supports M B n) (c : (F.filter (active M)).length ≤ n)
    (m : x ∈ wires F) (a : x &&& M ≠ 0) (b : x &&& M ∉ inputs.map (proj M).key) :
    x &&& M ∈ wanted M := by
  have u := join p h
  have v := cover p h
  have z := charge M F
  have y := h.2.2.2.2.2.2.2
  have perm := Footprint.permOfLen h.2.2.2.2.1 v (by rw [List.length_map];omega)
  exact perm.symm.subset ((proj M).first p.ok.1 m a b)

theorem apart (p : Valid F) (h : supports (stripe i ||| stripe j) B n)
    (extra : (wanted (stripe i ||| stripe j) ++ inputs.map (proj (stripe i ||| stripe j)).key).all
      (fun x => x &&& stripe i == 0 || x &&& stripe j == 0))
    (c : (F.filter (Physical.activePair i j)).length ≤ n) (g : Gate) (m : g ∈ F)
    (a : Physical.active i g) (b : Physical.active j g) : False := by
  have e : Physical.activePair i j = active (stripe i ||| stripe j) := by
    funext g
    simp only [Physical.activePair,Physical.active,active]
    bv_decide
  rw [e] at c
  have l : val g &&& stripe i ≠ 0 := bne_iff_ne.mp a
  have r : val g &&& stripe j ≠ 0 := bne_iff_ne.mp b
  have k := exactKeys p h c (x:=val g) (List.mem_append.mpr (.inl (List.mem_map_of_mem m))) (by bv_decide)
  have t := List.all_eq_true.mp extra (val g &&& (stripe i ||| stripe j))
    (List.mem_append.mpr ((Classical.em _).elim Or.inr (fun l => Or.inl (k l))))
  simp only [Bool.or_eq_true,beq_iff_eq] at t;bv_decide

theorem plus (p : Valid F) (h : supports (stripe i ||| stripe j) B 30)
    (extra : (wanted (stripe i ||| stripe j) ++ inputs.map (proj (stripe i ||| stripe j)).key).all
      (fun x => x &&& stripe i == 0 || x &&& stripe j == 0))
    (c : (F.filter (Physical.activePair i j)).length ≤ 30) (_ri : i ∈ positions) (rj : j ∈ positions) :
    (F.filter (Physical.active i)).length ≤ 15 := by
  have sum : ∀ G : List Gate, G ⊆ F → (G.filter (Physical.active i)).length +
      (G.filter (Physical.active j)).length ≤ (G.filter (Physical.activePair i j)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro s
      obtain ⟨m,t⟩ := List.cons_subset.mp s
      have u := ih t
      have v := apart p h extra c g m
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases a : Physical.active i g <;> cases b : Physical.active j g <;>
        simp [Physical.activePair,a,b] at * <;> omega
  have := sum F (List.Subset.refl _)
  have := Physical.activeBound p rj
  omega
end MC.Cut.Strip.Fold.Triad.MaskBound
