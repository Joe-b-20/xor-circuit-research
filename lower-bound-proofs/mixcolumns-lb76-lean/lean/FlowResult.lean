import FlowForest
import FlowExamples
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {T : Mask}

def starts (F : List Gate) := (Routes.shared F).filter fun g => decide (¬touches F g)

theorem Exact.number (q : Exact F T r) : (Routes.shared F).length = repeats F := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter fun g => decide (0 < extraAt F g)).length = (G.map (extraAt F)).sum from
    this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro s
    obtain ⟨m,w⟩ := List.cons_subset.mp s
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    by_cases l : 0 < extraAt F g
    · have z : 1 < weightAt F g := by unfold extraAt at l;omega
      obtain ⟨_,_,_,_,_,_,_,y⟩ := q.two m z
      rw [if_pos (decide_eq_true l),List.length_cons,ih w,extraAt,y];omega
    rw [if_neg (fun o => l (of_decide_eq_true o)),ih w];omega

theorem fewRoots (q : Exact F T r) (t : TreeLaw F T h k) : (starts F).length ≤ 2 := by
  have u : (starts F).Nodup := ((gatesND q.valid.fr).filter _).filter _
  apply subLen u (ys:=[h,k])
  intro g d
  obtain ⟨b,c⟩ := List.mem_filter.mp d
  obtain ⟨m,e⟩ := List.mem_filter.mp b
  have v := of_decide_eq_true e
  have a := of_decide_eq_true c
  unfold extraAt at v
  rcases (t g m (by omega)).2.2 with y|⟨l,s,w,f,_⟩
  · simpa using y.1
  exact (a ⟨l,s,w,f⟩).elim

def ForestCase (F : List Gate) :=
  ∃ T r i h j k, Exact F T r ∧ Channel F whole T i h j k ∧ TreeLaw F T h k ∧
    (Routes.shared F).Nodup ∧ (Routes.shared F).length = repeats F ∧
    3 + absent F ≤ (Routes.shared F).length ∧ (starts F).length ≤ 2

theorem boundary (p : Valid F) (s : F.length ≤ 87) (v : routedCost F ≤ 90) :
    ForestCase F := by
  have y := Lens.transfer p s
  obtain ⟨T,r,i,h,j,k,q,c,t⟩ := forest p v (by omega)
  exact ⟨T,r,i,h,j,k,q,c,t,(gatesND p.fr).filter _,q.number,by rw [q.number];omega,fewRoots q t⟩

theorem netThree (p : Valid F) (s : F.length ≤ 87) (v : repeats F ≤ absent F + 3) :
    F.length = 87 ∧ routedCost F = 90 ∧ repeats F = absent F + 3 ∧ ForestCase F := by
  have y := Lens.transfer p s
  have z := Routes.balance F
  exact ⟨by omega,by omega,by omega,boundary p s (by omega)⟩

/-- Every statement applies simultaneously to the same fresh subprogram. -/
structure Conditions (F : List Gate) : Prop where
  old : Lens.Candidate F
  allBases : ∀ H f, wellFormed H → Fresh H → WithBase F H whole f →
    kept F + absent F + Lens.saving F (tax F H f) < kept H + repeats F
  pressure : 88 + 2 * (affected F).length + (broad F).length + absent F ≤ F.length + repeats F
  difficult : ∃ r ∈ affected F, Hard F r ∧ 3 ≤ frequency F r ∧
      (frequency F r = 3 → Tight F (atBlock r) ∧ Single F (atBlock r))
  lowCost : routedCost F ≤ 90 → ForestCase F
  alternatives : ForestCase F ∨ 91 + absent F ≤ F.length + repeats F

theorem necessary (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.Sublist G ∧ wires G ⊆ wires F ∧ Conditions F := by
  obtain ⟨F,s,w,y⟩ := Lens.necessary h v
  have p := y.valid
  have a := y.high
  have d := Routes.balance F
  have b := extra p
  refine ⟨F,s,w,y,?_,by omega,bottleneck p a,boundary p a,?_⟩
  · intro H f ok fr m
    have := chargedCost p ok fr m;omega
  by_cases l : routedCost F ≤ 90
  · exact .inl (boundary p a l)
  exact .inr (by omega)

theorem goal : MC.Optimal88 ↔ ¬∃ F, Conditions F := by
  constructor
  · rintro h ⟨F,a⟩
    have := h.2 F a.old.valid.ok;have := a.old.high;omega
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,_,a⟩ := necessary h (by omega)
  exact n ⟨F,a⟩

#print axioms netThree
#print axioms necessary
#print axioms goal

end
end MC.Cut.Strip.Flow
