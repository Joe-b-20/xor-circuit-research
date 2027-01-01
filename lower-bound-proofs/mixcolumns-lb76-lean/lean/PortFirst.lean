import PortCost
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2200000
set_option maxRecDepth 6600
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {x : Mask}
variable {α : Type} [DecidableEq α] {z : α}

private theorem newest (f : Mask → α) (wf : wellFormed F) (fr : Fresh F)
    (m : z ∈ (wires F).map f) :
    ∃ x ∈ wires F, f x = z ∧ ∀ g ∈ F, f (val g) = z → g.1 ≠ x ∧ g.2 ≠ x := by
  induction F with
  | nil =>
    obtain ⟨x,v,h⟩ := List.mem_map.mp m
    exact ⟨x,v,h,by simp⟩
  | cons g F ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    rw [wires_cons,List.map_cons] at m
    by_cases i : f (val g) = z
    · refine ⟨val g,List.mem_cons_self,i,?_⟩
      intro k r _
      have p : k.1 ∈ wires F ∧ k.2 ∈ wires F := by
        rcases List.mem_cons.mp r with rfl|r
        · exact ⟨a,b⟩
        exact ⟨allWires w r (by simp [eqn]),allWires w r (by simp [eqn])⟩
      exact ⟨fun e => fr.1 (e ▸ p.1),fun e => fr.1 (e ▸ p.2)⟩
    obtain ⟨x,l,v,s⟩ := ih w fr.2 ((List.mem_cons.mp m).resolve_left (Ne.symm i))
    refine ⟨x,List.mem_cons_of_mem _ l,v,?_⟩
    intro k r c
    rcases List.mem_cons.mp r with rfl|r
    · exact False.elim (i c)
    exact s _ r c

def bulk (C : Code α) (A : Board) (x : Mask) :=
  C.lit (vector A x) && decide (2 ≤ (tickets C A).count x)

/-- If a nonzero signature occurs on a wire but not at the output ports,
its last occurrence must collect at least two marked uses. -/
theorem branch (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    (m : z ∈ (wires F).map (C.key ∘ vector (demand t F tag)))
    (v : z ≠ C.blank) (n : z ∉ inputs.map C.key) :
    z ∈ ((wires F).filter (bulk C (demand t F tag))).map (C.key ∘ vector (demand t F tag)) := by
  obtain ⟨x,i,h,k⟩ := newest _ p.ok.1 p.fr m
  simp only [Function.comp_apply] at h k
  refine List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨i,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩,h⟩
  · exact decide_eq_true (show C.key (vector (demand t F tag) x) ≠ C.blank by rw [h];exact v)
  apply decide_eq_true
  obtain ⟨a,b⟩ := single C (demand t F tag) x
  have u : (tickets C (demand t F tag)).count x ≠ 0 := fun e => v (h.symm.trans (a e))
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨_,y,j,r⟩ := b (by omega)
  rw [h] at r
  rcases List.mem_append.mp j with l|l
  · obtain ⟨g,d,q⟩ := List.mem_flatMap.mp l
    have off : tag g = y → g.1 ≠ x ∧ g.2 ≠ x := by
      intro e
      apply k g d
      rw [← balanced p eq,gatePort t p.fr tag d,e,r]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
    rcases q with ⟨a,b⟩|⟨a,b⟩
    · exact (off b.symm).1 a.symm
    exact (off b.symm).2 a.symm
  exact n (List.mem_map.mpr ⟨y,by rw [← (endpoints t).2.1];exact List.mem_map.mpr ⟨_,l,rfl⟩,r⟩)

theorem branches (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    {W : List α} (w : C.New (!t) W) :
    W.length ≤ ((wires F).filter (bulk C (demand t F tag))).length := by
  let A := demand t F tag
  have j : W ⊆ ((wires F).filter (bulk C A)).map (C.key ∘ vector A) := by
    intro z m
    refine branch C p eq ?_ (fun e => w.2.2.1 (e ▸ m)) (w.2.2.2 _ m)
    have n := pairedPort (A:=supply t F tag) (by rw [inputsOf];exact wiresND p.fr)
    rw [inputsOf,tagsOf,balanced p eq] at n
    rw [← List.map_map,n,List.map_append]
    exact List.mem_append.mpr (.inr (w.2.1 m))
  have u := subLen w.1 j
  rw [List.length_map] at u;exact u
#print axioms MC.Ports.branches
end MC.Ports
