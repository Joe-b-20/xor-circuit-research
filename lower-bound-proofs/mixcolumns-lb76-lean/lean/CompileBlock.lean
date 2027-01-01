import Complete95

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

theorem ready {I : Word} {G H : List Gate}
    (w : containsAll I G) (z : containsAll (G.map val ++ I) H) :
    containsAll I (H ++ G) :=
  Portals.appendRuns w z

/-- Delete zero and duplicate values. A gate using a free zero merely
repeats its other input, so no such gate needs to survive. -/
theorem discardZero {L : List Gate} (h : containsAll (0 :: inputs) L) :
    ∃ G, wellFormed G ∧ Fresh G ∧ G.length ≤ L.length ∧ G.Sublist L ∧
      ∀ x ∈ L.map val ++ (0 :: inputs), x ≠ 0 → x ∈ wires G := by
  induction L with
  | nil =>
    refine ⟨[],rfl,True.intro,Nat.le_refl _,List.Sublist.refl _,?_⟩
    intro x m n
    exact (List.mem_cons.mp m).resolve_left n
  | cons g L ih =>
    obtain ⟨a,b,u⟩ := h
    obtain ⟨G,w,f,l,s,d⟩ := ih u
    by_cases old : val g = 0 ∨ val g ∈ wires G
    · refine ⟨G,w,f,Nat.le_succ_of_le l,s.cons g,?_⟩
      intro x m n
      rcases List.mem_cons.mp m with rfl|q
      · exact old.resolve_left n
      exact d _ q n
    have hn : val g ≠ 0 := fun e => old (.inl e)
    have fresh : val g ∉ wires G := fun m => old (.inr m)
    have na : g.1 ≠ 0 := by
      intro z
      have e : val g = g.2 := by simp [val,z]
      exact fresh (d _ (e.symm ▸ b) hn)
    have nb : g.2 ≠ 0 := by
      intro z
      have e : val g = g.1 := by simp [val,z]
      exact fresh (d _ (e.symm ▸ a) hn)
    refine ⟨g::G,wf_cons.mpr ⟨⟨d _ a na,d _ b nb⟩,w⟩,⟨fresh,f⟩,
      Nat.succ_le_succ l,s.cons₂ g,?_⟩
    intro x m n
    exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (fun q => d x q n))

theorem assembleSub {L : List Gate} (h : containsAll (0 :: inputs) L)
    (o : outputs ⊆ L.map val ++ (0 :: inputs)) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length ≤ L.length ∧ G.Sublist L := by
  obtain ⟨G,w,f,l,s,d⟩ := discardZero h
  have nz : (0 : Mask) ∉ outputs := by native_decide
  exact ⟨G,⟨w,fun x m => d x (o m) (fun e => nz (e ▸ m))⟩,f,l,s⟩

theorem assemble {L : List Gate} (h : containsAll (0 :: inputs) L)
    (o : outputs ⊆ L.map val ++ (0 :: inputs)) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length ≤ L.length ∧ G ⊆ L := by
  obtain ⟨G,c,f,l,s⟩ := assembleSub h o
  exact ⟨G,c,f,l,s.subset⟩

end MC.Cut.Strip.Fold.Triad.Core
