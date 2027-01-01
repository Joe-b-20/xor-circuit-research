import Cases95
import DoublePairBoundary
import PortalBasis
namespace MC.Cut.Strip.Fold.Triad
open MC.Footprint Routes Lens Flow Trail Portals Harbor Bridge Physical Classical
noncomputable section

def At95 (F : List Gate) : Prop :=
  (affected F).length = 3 ∧ (branchBlocks F).length = 1 ∧ Rich F ∧
    matchesSet (affected F) support76 ∧ Saturated F ∧
    ∃ r ∈ affected F, 6 ≤ frequency F r ∧
      ∀ n, CanSave F r n → n + 4 ≤ frequency F r

def At94 (F : List Gate) : Prop :=
  F.length = 77 ∧ (affected F).length = 3 ∧ (branchBlocks F).length = 0 ∧
    matchesSet (affected F) support77 ∧ Saturated F ∧
    ∃ W, Fold.Band F 2 7 W ∧ ¬Forked F 2

theorem at95 {F : List Gate} (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    At95 F := by
  obtain ⟨n,b,z⟩ := Drop.shape95 p l c
  have t := equalityCase p (by omega)
  obtain ⟨r,a,v⟩ := allocatedGap p 3 (by omega)
  have h := v _ (floorIn p r)
  have m := of_decide_eq_true (List.mem_filter.mp a).2
  rw [guaranteed,if_pos m] at h
  refine ⟨n,b,z,narrow76 p l n,t,r,a,?_,fun u q => by have := v u q;omega⟩
  split at h <;> omega

theorem at94 {F : List Gate} (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94) :
    At94 F := by
  obtain ⟨n,b,k,h⟩ := bound94 p l c
  exact ⟨k,n,b,narrow77 p l c,equalityCase p (by omega),h⟩

/-- The inequalities hold together for one normalized representative. -/
structure Obstruction95 (F : List Gate) : Prop where
  old : Candidate F
  adjacent : ∀ i ∈ positions, Multi.requirement i ≤ (F.filter (Multi.involved i)).length
  incidences : 229 ≤ Multi.incidences F
  special : F.length ≤ 78 → 0 ∈ affected F ∨ 3 ∈ affected F
  spread : F.length ≤ 77 → 3 ≤ (affected F).length
  triples : F.length ≤ 77 → ¬affected F ⊆ [2,3,6] ∧ ¬affected F ⊆ [0,2,5] ∧ ¬affected F ⊆ [0,2,6]
  gap : ∀ k, F.length + k * (affected F).length < 88 + Routes.absent F →
      ∃ r ∈ affected F, ∀ n, CanSave F r n → n + k < frequency F r
  boundary : F.length ≤ 77 → routedCost F = 94 → At94 F
  low : F.length ≤ 76 → 95 ≤ routedCost F ∧ 19 + Routes.absent F ≤ Routes.repeats F ∧
      (routedCost F = 95 → At95 F)

theorem reduce95 {G : List Gate} (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction95 F := by
  obtain ⟨F,n,b⟩ := reduce87 h l
  have p := b.previous.valid
  refine ⟨F,n,b,fun _ => Multi.adjacent p,Multi.incidenceBound p,mustCross p,
    spread77 p,excluded p,allocatedGap p,at94 p,?_⟩
  intro s
  exact ⟨(charge95 p s).1,(charge95 p s).2,at95 p s⟩

theorem unrestrictedAt76new {G : List Gate} (h : Computes G) (l : G.length ≤ 76) :
    ∃ F, Valid F ∧ F.length = 76 ∧ 3 ≤ (affected F).length ∧
      (0 ∈ affected F ∨ 3 ∈ affected F) ∧ 95 ≤ routedCost F ∧
      19 + Routes.absent F ≤ Routes.repeats F ∧
      (routedCost F = 95 → At95 F) ∧ Obstruction95 F := by
  obtain ⟨F,n,b⟩ := reduce95 h (by omega)
  have t := b.old.low
  obtain ⟨q,r,c⟩ := b.low (by omega)
  exact ⟨F,b.old.previous.valid,by omega,b.spread (by omega),b.special (by omega),q,r,c,b⟩

/-- This is a reduction. The right-hand side remains unproved. -/
theorem optimalIffNoObstruction95 : MC.Optimal88 ↔ ¬∃ F, Obstruction95 F := by
  constructor
  · rintro ⟨_,h⟩ ⟨F,c⟩
    have := h F c.old.previous.valid.ok
    have := c.old.high
    omega
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt; intro k
  obtain ⟨F,_,b⟩ := reduce95 h (by omega)
  exact none ⟨F,b⟩

#print axioms unrestrictedAt76new
#print axioms reduce95
#print axioms optimalIffNoObstruction95
end
end MC.Cut.Strip.Fold.Triad
