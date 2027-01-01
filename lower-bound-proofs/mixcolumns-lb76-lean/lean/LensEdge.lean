import LensParent
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

def touches (F : List Gate) (g : Gate) :=
  ∃ h ∈ F, 1 < weightAt F h ∧ (val h = g.1 ∨ val h = g.2)

theorem single (p : Valid F) (m : g ∈ F) (h : ¬touches F g) : loadAt F g ≤ 1 := by
  by_cases b : val g ∈ stage F
  · have t : hits F g = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j _ v
      have y := (boxInfo _ j F).1 b
      simp [payAt,privateAt,y] at v
    simp [loadAt,retained,b,t]
  have a : Quiet F g.1 := fun k u e => Nat.le_of_not_gt fun l => h ⟨k,u,l,.inl e⟩
  have c : Quiet F g.2 := fun k u e => Nat.le_of_not_gt fun l => h ⟨k,u,l,.inr e⟩
  have d : (hits F g).Nodup := (show positions.Nodup by decide).filter _
  rw [loadAt,retained,if_neg b,Nat.zero_add]
  exact rare d (fun _ s _ t l => pairBlocked p m a c s t l)

/-- Count only the extra occurrences at gates whose direct parents
include an already multiply charged gate. -/
def linked (F : List Gate) (g : Gate) := if touches F g then extraAt F g else 0
def links (F : List Gate) := (F.map (linked F)).sum
def roots (F : List Gate) := (F.map fun g => extraAt F g - linked F g).sum

theorem linkLimit (p : Valid F) : copies F ≤ links F ∧ links F + roots F = repeats F ∧
    absent F ≤ blanks F := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.map (excess F)).sum ≤ (G.map (linked F)).sum ∧
      (G.map (linked F)).sum + (G.map fun g => extraAt F g - linked F g).sum = (G.map (extraAt F)).sum ∧
      (G.map fun g => 1 - weightAt F g).sum ≤ (G.map fun g => 1 - loadAt F g).sum
      from this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil => intro _;simp
  | cons g G ih =>
    intro s
    obtain ⟨m,r⟩ := List.cons_subset.mp s
    obtain ⟨a,b,c⟩ := ih r
    have e := lighter F g
    have d := single p m
    simp only [List.map_cons,List.sum_cons,linked,excess,extraAt] at *
    by_cases z : touches F g
    · rw [if_pos z];exact ⟨by omega,by omega,by omega⟩
    have e1 := d z
    rw [if_neg z];exact ⟨by omega,by omega,by omega⟩

theorem atEdge (p : Valid F) (g : Gate) (m : g ∈ F) (a : 1 < loadAt F g) :
    touches F g := Classical.byContradiction (fun u => by have := single p m u;omega)

/-- Charge all extra uses of the first repeated gate in each component
against the old route count. -/
theorem bound (p : Valid F) :
    88 + blanks F + roots F ≤ F.length + repeats F := by
  have := lower p;have := linkLimit p;omega

theorem early (p : Valid F) (s : G ⊆ F) (w : wellFormed G) (m : g ∈ G)
    (y : touches F g) : ∃ k ∈ G, 1 < weightAt F k ∧ (val k = g.1 ∨ val k = g.2) := by
  obtain ⟨k,r,e,h⟩ := y
  have u : val k ∈ wires G := allWires w m (by rcases h with a|a <;> simp [eqn,a])
  rcases List.mem_append.mp u with u|u
  · obtain ⟨a,b,c⟩ := List.mem_map.mp u
    have t := sameGate p.fr r (s b) c
    rw [t] at b;exact ⟨k,b,e,h⟩
  have d : val k ∈ stage F := (stageInfo p.fr).1 u
  have z : usesAt F k = [] := by
    apply List.filter_eq_nil_iff.mpr;intro j _ a
    simp [privateAt,(boxInfo _ j F).1 d] at a
  simp [weightAt,retained,d,z] at e

theorem first (p : Valid F) (s : G ⊆ F) (w : wellFormed G) (fr : Fresh G)
    (u : ∃ g ∈ G, 1 < weightAt F g) : ∃ g ∈ G, 1 < weightAt F g ∧ ¬touches F g := by
  induction G with
  | nil => simp at u
  | cons g G ih =>
    obtain ⟨m,r⟩ := List.cons_subset.mp s
    obtain ⟨⟨a,b⟩,d⟩ := wf_cons.mp w
    by_cases h : ∃ k ∈ G, 1 < weightAt F k
    · obtain ⟨k,l,t⟩ := ih r d fr.2 h;exact ⟨k,List.mem_cons_of_mem _ l,t⟩
    obtain ⟨k,l,t⟩ := u
    have v := (List.mem_cons.mp l).resolve_right (fun q => h ⟨_,q,t⟩)
    subst k
    refine ⟨g,List.mem_cons_self,t,?_⟩
    intro e
    obtain ⟨q,j,n,z⟩ := early p s w List.mem_cons_self e
    rcases List.mem_cons.mp j with rfl|j
    · have y : val q ∈ wires G := by rcases z with z|z <;> rw [z] <;> assumption
      exact fr.1 y
    exact h ⟨q,j,n⟩

theorem rootExists (p : Valid F) (h : 0 < repeats F) : 0 < roots F := by
  have a : ∃ g ∈ F, 1 < weightAt F g := by
    apply Classical.byContradiction;intro n
    have z : (F.map (extraAt F)).sum = 0 := by
      apply zeros;intro x m
      obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
      have s : weightAt F g ≤ 1 := Nat.le_of_not_gt fun u => n ⟨g,l,u⟩
      unfold extraAt;omega
    unfold repeats at h;omega
  obtain ⟨g,m,u,v⟩ := first p (List.Subset.refl _) p.ok.1 p.fr a
  let f := fun g => extraAt F g - linked F g
  have h := (List.perm_cons_erase m).map f
  change 0 < (F.map f).sum
  rw [h.sum_nat,List.map_cons,List.sum_cons]
  have e : 0 < f g := by unfold f linked extraAt;rw [if_neg v];omega
  omega

theorem strict (p : Valid F) (h : F.length ≤ 87) :
    89 + blanks F ≤ F.length + repeats F := by
  have y := bound p
  have := rootExists p (by omega);omega

theorem isolated88 (p : Valid F) (a : ∀ g ∈ F, 1 < weightAt F g → ¬touches F g) :
    88 ≤ F.length := by
  have z : copies F = 0 := by
    apply zeros;intro x m
    obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
    have v : loadAt F g ≤ 1 := by
      by_cases e : 1 < weightAt F g
      · exact single p l (a g l e)
      have := lighter F g;omega
    unfold excess;omega
  have := lower p;omega

theorem oneMore88 (p : Valid F) (a : repeats F ≤ absent F + 1) : 88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro v
  have := strict p (by omega);have := linkLimit p;omega

#print axioms strict
#print axioms isolated88

end
end MC.Cut.Strip.Lens
