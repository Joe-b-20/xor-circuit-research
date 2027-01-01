import PathForest
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
def tickets (a b c d : Gate) : List (Nib × Mask) :=
  [(1,a.1),(1,a.2),(2,b.1),(2,b.2),(4,c.1),(4,c.2),(8,d.1),(8,d.2)]

/-- A four-path bound. Neither the AES output formula nor restrictions on
gate depth are needed for this lemma. -/
theorem fiveWith {P : List (Nib × Mask) → Prop} (p : wellFormed F) (nd : (roots F).Nodup) {a b c d : Gate}
    (pairs : ∀ g ∈ [a,b,c,d], g.1 ∈ wires F ∧ g.2 ∈ wires F ∧
        quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2)
    (init : P (tickets a b c d)) (emp : P [])
    (step : ∀ g ∈ F, ∀ S, P S → P (moved (val g) (tail g) S) ∧
      ∀ X, P X → P ((hit (val g) S,edge g)::X)) :
    ∃ L U, L.map Prod.snd = labels F ∧ subsum L 1 = val a ∧ subsum L 2 = val b ∧
      subsum L 4 = val c ∧ subsum L 8 = val d ∧ U.length ≤ 5 ∧ known L U ∧ P L := by
  have n : ((base F).map key).Nodup := nd
  have f := circuitForest p (List.Subset.refl (base F))
  have w : supported (tickets a b c d) ((F.filter incoming).map val ++ base F) := by
    have t (g : Gate) (u : g ∈ [a,b,c,d]) :
        g.1 ∈ (F.filter incoming).map val ++ base F ∧
        g.2 ∈ (F.filter incoming).map val ++ base F := by
      obtain ⟨r,s,e,i,_⟩ := pairs _ u
      exact ⟨locate r e,locate s i⟩
    intro q h
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (t a (by simp)).1
    · exact (t a (by simp)).2
    · exact (t b (by simp)).1
    · exact (t b (by simp)).2
    · exact (t c (by simp)).1
    · exact (t c (by simp)).2
    · exact (t d (by simp)).1
    exact (t d (by simp)).2
  have bal : balanced (tickets a b c d) := by
    intro x
    have e (g : Gate) (u : g ∈ [a,b,c,d]) := (pairs g u).2.2.2.2
    simp only [tickets,observe,e a (by simp),e b (by simp),e c (by simp),e d (by simp)]
    bv_decide
  have z : mass (tickets a b c d) = 0 := by simp only [mass,tickets,observe,if_true];decide
  have h : known (tickets a b c d) [] := by
    intro i v
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> left <;> simp
  obtain ⟨L,U,s,t,v,_,j,j1⟩ := traceWith init (fun g m => step g (List.mem_filter.mp m).1) emp f n w bal z h
  refine ⟨L,U,s,?_,?_,?_,?_,v,j,j1⟩
  all_goals
    rw [t _ (by unfold single;decide)]
    simp [tickets,subsum,val]

theorem fiveSigns (p : wellFormed F) (nd : (roots F).Nodup) {a b c d : Gate}
    (pairs : ∀ g ∈ [a,b,c,d], g.1 ∈ wires F ∧ g.2 ∈ wires F ∧
        quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2) :
    ∃ L U, L.map Prod.snd = labels F ∧ subsum L 1 = val a ∧ subsum L 2 = val b ∧
      subsum L 4 = val c ∧ subsum L 8 = val d ∧ U.length ≤ 5 ∧ known L U := by
  obtain ⟨L,U,s,t,v,i,j,m,k,_⟩ := fiveWith (P:=fun _ => True) p nd (a:=a) (b:=b) (c:=c) (d:=d) pairs trivial trivial
    (fun _ _ _ _ => ⟨trivial,fun _ _ => trivial⟩)
  exact ⟨L,U,s,t,v,i,j,m,k⟩
end MC.Cut.Strip.Fold.Triad.Exterior
