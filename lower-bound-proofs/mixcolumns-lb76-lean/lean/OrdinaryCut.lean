import MultiBounds
import StageEquality
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

/-- If the two paired blocks stay within their windows, we can charge 25
    gates to stripes 5 and 6, four to the excluded column 2, and at least
    49 other gates. No assumption on the number of routed uses is needed. -/
theorem ordinary78 (p : Valid F) (h : affected F ⊆ [2,5,6,7]) :
    78 + Joint.margin F 1 + Bundle.Stage.late (plan F) 1 + Joint.margin F 4 +
      Bundle.Stage.late (plan F) 4 ≤ F.length := by
  have := block2567 p h
  have := Multi.twentyFive p
  omega

theorem tail82 (p : Valid F) (h : affected F ⊆ [5,6,7]) :
    82 + Joint.paid F 7 + Joint.margin F 4 + Bundle.Stage.late (plan F) 4 ≤ F.length := by
  have := block567 p h
  have := Multi.twentyFive p
  omega

theorem unpaired (F : List Gate) (a : 0 ∉ affected F) (b : 3 ∉ affected F) :
    affected F ⊆ [2,5,6,7] := by
  intro i m
  have s := (List.mem_filter.mp m).1
  have v : i ≠ 0 := fun e => a (e ▸ m)
  have w : i ≠ 3 := fun e => b (e ▸ m)
  simp [blocks] at s
  simp;omega

theorem paired (p : Valid F) (n : F.length ≤ 77) :
    0 ∈ affected F ∨ 3 ∈ affected F := by
  by_cases a : 0 ∈ affected F
  · exact .inl a
  right;apply Classical.byContradiction;intro b
  have := ordinary78 p (unpaired F a b)
  omega

theorem forcedTwo (p : Valid F) (h : affected F ⊆ [2,5,6,7]) (n : F.length ≤ 81) :
    2 ∈ affected F := by
  apply Classical.byContradiction;intro b
  have t : affected F ⊆ [5,6,7] := by
    intro i m
    exact (List.mem_cons.mp (h m)).resolve_left (fun e => b (e ▸ m))
  have := tail82 p t;omega

theorem exact78 (p : Valid F) (h : affected F ⊆ [2,5,6,7]) (n : F.length ≤ 78) :
    F.length = 78 ∧ (F.filter (activePair 5 6)).length = 25 ∧
      (F.filter (Multi.both 5)).length = 18 ∧ (F.filter (Multi.joining F 5)).length = 7 ∧
      Joint.paid F 7 = 0 ∧ Joint.paid F 2 ≤ 1 ∧ Bundle.delta (plan F) 1 = 0 ∧
      Bundle.delta (plan F) 4 ≤ 1 ∧ (Joint.paid F 2 = 0 ∨
        Bundle.delta (plan F) 4 = 1 ∧ ¬Bundle.near (plan F) 4) := by
  have s : [0,1,3,4] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 5 6 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 5),Nat.add_zero] at b
  have q := block2567 p h
  have w := Multi.twentyFive p
  have a : 18 ≤ (F.filter (Multi.both 5)).length := Multi.firstCost (i:=5) p.ok (by decide)
  have z : 7 ≤ (F.filter (Multi.joining F 5)).length := Multi.joins (i:=5) p (by decide)
  have y := Multi.separated F 5
  rw [Multi.pair_eq,show (5+1)%8 = 6 by decide] at y
  refine ⟨by omega,by omega,by omega,by omega,Bundle.Stage.tight2567 (validPlan p) ?_⟩
  change kept F + _ + _ + _ + _ ≤ 49 + Joint.paid F 5 + Joint.paid F 6
  omega

theorem forcedSeven (p : Valid F) (h : affected F ⊆ [2,5,6,7]) (n : F.length ≤ 78) :
    7 ∈ affected F := by
  apply Classical.byContradiction;intro v
  have u : affected F ⊆ [2,5,6] := by
    intro i m
    have t := h m
    have w : i ≠ 7 := fun e => v (e ▸ m)
    simp at t; simp; omega
  have s : [0,1,3,4,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s u (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 5 5 (by native_decide) (by native_decide)
  rw [single] at b
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  have w := activeBound p (k:=5) (by decide)
  have r := Bundle.Stage.tight256 (validPlan p) (by
    change kept F + _ + _ + _ + _ + _ ≤ 59 + Joint.paid F 5
    omega)
  have t := (exact78 p h n).2.2.2.2.2.2.1
  exact absurd (r.2.2.2.1.symm.trans t) (by decide)

theorem absentSeven79 (p : Valid F) (h : affected F ⊆ [2,5,6]) : 79 ≤ F.length := by
  apply Nat.le_of_not_gt;intro v
  have b : affected F ⊆ [2,5,6,7] := fun _ m => (by decide : [2,5,6] ⊆ [2,5,6,7]) (h m)
  exact (by decide : 7 ∉ ([2,5,6] : List Nat)) (h (forcedSeven p b (by omega)))
#print axioms paired
#print axioms forcedSeven
end
end MC.Cut.Strip.Fold.Triad.Physical
