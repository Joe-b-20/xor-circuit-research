import PortRank
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U D : Word} {tag : Gate → Mask} {i j : Nat} {g : Gate}

theorem paidPair (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8) (s : j < 8)
    (v : D ⊆ active F tag i) (w : D ⊆ active F tag j)
    (n : IndependentAt (~~~(basisMask t i &&& basisMask t j)) D) :
    floorAt t i + floorAt t j + 2*D.length ≤
      mass (!t) T (project i).lit + mass (!t) T (project j).lit := by
  have u := rankPair p eq r s v w n
  rw [(account p eq r).2.1,(account p eq s).2.1]
  unfold priceAt;dsimp only;omega

theorem nz (wf : wellFormed F) (fr : Fresh F) (m : g ∈ F) :
    g.1 ≠ 0 ∧ g.2 ≠ 0 := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    rcases List.mem_cons.mp m with rfl|q
    · constructor
      · intro e;apply fr.1
        rw [show val g = g.2 by unfold val;bv_decide];exact b
      intro e;apply fr.1
      rw [show val g = g.1 by unfold val;bv_decide];exact a
    exact ih w fr.2 q

theorem resultNZ (p : Duality t F T U) (eq : U = F.map tag)
    (m : g ∈ F) (h : (project i).lit (tag g)) : val g ≠ 0 := by
  intro z
  have off : (0 : Mask) ∉ primary (demand t F tag) := by
    intro k
    obtain ⟨⟨a,b⟩,u,e⟩ := List.mem_map.mp k
    change a = 0 at e
    subst a
    rcases List.mem_append.mp u with l|l
    · obtain ⟨y,r,d⟩ := List.mem_flatMap.mp l
      obtain ⟨r1,r2⟩ := nz p.ok.1 p.fr r
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at d
      rcases d with a|a
      · exact r1 a.1.symm
      exact r2 a.1.symm
    have bad : (0 : Mask) ∈ rows t := by rw [← (endpoints t).1];exact List.mem_map.mpr ⟨_,l,rfl⟩
    have no : (0 : Mask) ∉ rows t := by cases t <;> native_decide
    exact no bad
  have v := gatePort t p.fr tag m
  rw [balanced p eq,z,offBoard _ off] at v
  rw [← v] at h
  have zero : (project i).key 0 = (project i).blank := by simp [Footprint.project]
  exact (of_decide_eq_true h) zero

theorem twoInputs (a : Mask) (z : a = 0) (l : g.1 ≠ 0) (r : g.2 ≠ 0)
    (n : val g ≠ 0) : IndependentAt (~~~a) [g.1,g.2] := by
  subst a
  unfold IndependentAt
  simp only [Innovations.sums,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
  unfold val at n
  bv_decide

theorem inputsActive (m : g ∈ F) (h : (project i).lit (tag g)) :
    [g.1,g.2] ⊆ active F tag i := by
  intro x v
  apply List.mem_flatMap.mpr
  exact ⟨g,List.mem_filter.mpr ⟨m,h⟩,by simp [eqn] at *;exact v.imp_right Or.inl⟩

theorem four (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8) (s : j < 8)
    (u : basisMask t i &&& basisMask t j = 0) (m : g ∈ F)
    (h : (project i).lit (tag g)) (k : (project j).lit (tag g)) :
    floorAt t i + floorAt t j + 4 ≤
      mass (!t) T (project i).lit + mass (!t) T (project j).lit := by
  obtain ⟨x,y⟩ := nz p.ok.1 p.fr m
  exact paidPair p eq r s (inputsActive m h) (inputsActive m k)
    (twoInputs _ u x y (resultNZ p eq m h))

def disjointPairs (t : Bool) :=
  (List.range 8).flatMap fun i =>
    ((List.range i).filter fun j => (basisMask t i &&& basisMask t j) == 0).map (i,·)
theorem census : (disjointPairs false).length = 13 ∧ (disjointPairs true).length = 16 :=
  by native_decide
#print axioms MC.Ports.four
end MC.Ports
