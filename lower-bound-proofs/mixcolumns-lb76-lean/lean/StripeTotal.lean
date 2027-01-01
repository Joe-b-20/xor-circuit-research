import StripeFirst
import StripeJoin
import Outside
import StageAdjacent

namespace MC.Cut.Strip.Fold.Triad.Physical
open Classical MC.Footprint Joint Routes Lens
noncomputable section
variable {F : List Gate} {k : Nat} {C : List Nat}

theorem counts (F : List Gate) (k : Nat) :
    (F.filter (internal k)).length + (F.filter (joining F k)).length ≤ (F.filter (active k)).length := by
  suffices ∀ G : List Gate, (G.filter (internal k)).length +
      (G.filter (joining F k)).length ≤ (G.filter (active k)).length from this F
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : internal k g → active k g := by
      intro q
      exact bne_iff_ne.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp q).2)
    have b : joining F k g → active k g := by
      intro q
      exact bne_iff_ne.mpr (of_decide_eq_true q).2.1
    have d : internal k g → joining F k g → False := by
      intro x y
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp x).1
      have l : g.1 &&& stripe k ≠ 0 := of_decide_eq_true u
      have r : g.2 &&& stripe k ≠ 0 := of_decide_eq_true v
      exact (of_decide_eq_true y).1.elim l r
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split <;> split <;> split <;> try simp only [List.length_cons]
    all_goals first | omega | grind

theorem activeBound (p : Valid F) (s : k ∈ positions) :
    15 ≤ (F.filter (active k)).length := by
  have := eight p s
  have := seven p s
  have := counts F k
  omega

theorem projected (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (z : ∀ i ∈ C, Lens.window i &&& stripe k = 0) :
    kept F + (C.map (Bundle.size (Lens.plan F))).sum + (F.filter (active k)).length ≤
      F.length + Joint.paid F k :=
  Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (planSize F C) _) _) (outsideStripe p s n c z)

theorem cleanOf (F : List Gate) (s : C ⊆ positions) {D : List Nat} (h : affected F ⊆ D)
    (d : ∀ i ∈ C, block i ∉ D) : Clean F C := by
  intro i u v
  exact d i u (h (List.mem_filter.mpr ⟨blockMem (s u),decide_eq_true v⟩))

theorem bound56 (p : Valid F) (h : affected F ⊆ [5,6]) :
    69 + (F.filter (active 5)).length + Joint.margin F 4 + Bundle.Stage.late (plan F) 4 ≤ F.length := by
  let C := [0,1,2,3,4,7]
  have s : C ⊆ positions := by decide
  have b := projected (k:=5) p s (by decide) (cleanOf F s h (by decide)) (by decide)
  have q := Bundle.Stage.group56 (Lens.validPlan p)
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
  change 69 + Joint.paid F 5 + Joint.margin F 4 + _ ≤ kept F + _ + _ + _ + _ + _ + _ at q
  omega

theorem bound67 (p : Valid F) (h : affected F ⊆ [6,7]) :
    68 + (F.filter (active 6)).length + (Joint.paid F 7 - Bundle.Stage.late (plan F) 7) ≤ F.length := by
  let C := [0,1,2,3,4,5]
  have s : C ⊆ positions := by decide
  have b := projected (k:=6) p s (by decide) (cleanOf F s h (by decide)) (by decide)
  have q := Bundle.Stage.group67 (Lens.validPlan p)
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
  change 68 + Joint.paid F 6 + (Joint.paid F 7 - _) ≤ kept F + _ + _ + _ + _ + _ + _ at q
  omega

theorem neighbors (p : Valid F) :
    (affected F ⊆ [5,6] → 84 ≤ F.length) ∧ (affected F ⊆ [6,7] → 83 ≤ F.length) := by
  constructor
  · intro h
    have := bound56 p h
    have := activeBound p (k:=5) (by decide)
    omega
  intro h
  have := bound67 p h
  have := activeBound p (k:=6) (by decide)
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
