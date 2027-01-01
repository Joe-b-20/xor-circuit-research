import HeadBound
import StageBoost
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
theorem withoutTwo (p : Valid F) (h : affected F ⊆ [5,6,7]) :
    58 + (F.filter (activePair 5 6)).length + Joint.margin F 4 +
      Bundle.Stage.late (plan F) 4 ≤ F.length := by
  have s : [0,1,2,3,4] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 5 6 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group567Strong (validPlan p) (boosted (validPlan p))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 5),Nat.add_zero] at b
  change 58 + Joint.paid F 5 + Joint.paid F 6 + Joint.margin F 4 + _ ≤
    kept F + _ + _ + _ + _ + _ at q
  omega

theorem compactTail (p : Valid F) (h : affected F ⊆ [5,6,7]) : 83 ≤ F.length := by
  have := withoutTwo p h;have := Multi.twentyFive p;omega

theorem neighbor67 (p : Valid F) (h : affected F ⊆ [6,7]) :
    69 + (F.filter (active 6)).length ≤ F.length := by
  have s : [0,1,2,3,4,5] ⊆ positions := by decide
  have b := projected (k:=6) p s (by decide) (cleanOf F s h (by decide)) (by decide)
  have q := Bundle.Stage.group67Strong (validPlan p) (boosted (validPlan p))
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
  change 69 + Joint.paid F 6 ≤ kept F + _ + _ + _ + _ + _ + _ at q
  omega

theorem aroundSix (p : Valid F) (h : affected F ⊆ [5,6] ∨ affected F ⊆ [6,7]) :
    84 ≤ F.length := by
  rcases h with v|v
  · exact (neighbors p).1 v
  have := neighbor67 p v; have := activeBound p (k:=6) (by decide);omega

theorem weakSeven (p : Valid F) (h : affected F ⊆ [5,6]) (z : Joint.paid F 7 = 0) :
    85 ≤ F.length := by
  have s : [0,1,2,3,4,7] ⊆ positions := by decide
  have b := projected (k:=5) p s (by decide) (cleanOf F s h (by decide)) (by decide)
  have q := Bundle.Stage.group56Empty (validPlan p) (boosted (validPlan p)) z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
  change 70 + Joint.paid F 5 + _ + Joint.margin F 4 + _ ≤ kept F + _ + _ + _ + _ + _ + _ at q
  have := activeBound p (k:=5) (by decide)
  omega

theorem tailTwo (p : Valid F) (h : affected F ⊆ [2,5,6,7]) (n : F.length ≤ 82) :
    2 ∈ affected F := by
  apply Classical.byContradiction;intro b
  have t : affected F ⊆ [5,6,7] := by
    intro i m
    exact (List.mem_cons.mp (h m)).resolve_left (fun e => b (e ▸ m))
  have := compactTail p t;omega

theorem alternate (p : Valid F) (h : affected F ⊆ [5,6,7]) (n : F.length ≤ 83) :
    5 ∈ affected F ∧ 7 ∈ affected F := by
  by_cases a : 5 ∈ affected F
  · refine ⟨a,?_⟩
    apply Classical.byContradiction;intro e
    have u : affected F ⊆ [5,6] := by
      intro i m
      have t := h m
      have w : i ≠ 7 := fun v => e (v ▸ m)
      simp at t; simp; omega
    have := aroundSix p (.inl u);omega
  have u : affected F ⊆ [6,7] := fun _ m => (List.mem_cons.mp (h m)).resolve_left (fun e => a (e ▸ m))
  have := aroundSix p (.inr u);omega

#print axioms compactTail
#print axioms aroundSix
#print axioms weakSeven
end
end MC.Cut.Strip.Fold.Triad.Physical
