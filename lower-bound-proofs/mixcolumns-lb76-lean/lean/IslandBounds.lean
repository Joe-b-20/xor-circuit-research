import PhysicalFamily
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
theorem stripeSeven (p : Valid F) : 27 ≤ (F.filter (active 7)).length := by
  have := eight p (i:=7) (by decide)
  have := nineteen p
  have := counts F 7
  omega

theorem single (k : Nat) : activePair k k = active k := by
  funext g; simp [activePair]

theorem block256 (p : Valid F) (h : affected F ⊆ [2,5,6]) :
    63 + (F.filter (active 5)).length + Bundle.Stage.spare (plan F) 6 +
      Joint.margin F 1 + Bundle.Stage.late (plan F) 1 + Joint.margin F 4 +
        Bundle.Stage.late (plan F) 4 ≤ F.length := by
  let C := [0,1,3,4,7]
  have s : C ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 5 5 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group256 (Lens.validPlan p)
  rw [single] at b
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  change 59 + Joint.paid F 5 + _ + Joint.margin F 1 + _ + Joint.margin F 4 + _ ≤
    kept F + _ + _ + _ + _ + _ at q
  omega

theorem block267 (p : Valid F) (h : affected F ⊆ [2,6,7]) :
    63 + (F.filter (active 6)).length + Joint.margin F 1 + Bundle.Stage.late (plan F) 1 +
      Joint.margin F 4 + Bundle.toll (plan F) 5 + Bundle.Stage.late (plan F) 5 ≤ F.length := by
  let C := [0,1,3,4,5]
  have s : C ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 6 6 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group267 (Lens.validPlan p)
  rw [single] at b
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  change 59 + Joint.paid F 6 + Joint.margin F 1 + _ + Joint.margin F 4 + _ + _ ≤
    kept F + _ + _ + _ + _ + _ at q
  omega

theorem block567 (p : Valid F) (h : affected F ⊆ [5,6,7]) :
    57 + (F.filter (activePair 5 6)).length + Joint.paid F 7 + Joint.margin F 4 +
      Bundle.Stage.late (plan F) 4 ≤ F.length := by
  let C := [0,1,2,3,4]
  have s : C ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 5 6 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group567 (Lens.validPlan p)
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 5),Nat.add_zero] at b
  change 57 + Joint.paid F 5 + Joint.paid F 6 + Joint.paid F 7 + Joint.margin F 4 + _ ≤
    kept F + _ + _ + _ + _ + _ at q
  omega

theorem block2567 (p : Valid F) (h : affected F ⊆ [2,5,6,7]) :
    53 + (F.filter (activePair 5 6)).length + Joint.margin F 1 + Bundle.Stage.late (plan F) 1 +
       Joint.margin F 4 + Bundle.Stage.late (plan F) 4 ≤ F.length := by
  let C := [0,1,3,4]
  have s : C ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[2])
    (by decide) (by native_decide) (by decide) 5 6 (by native_decide) (by native_decide)
  have q := Bundle.Stage.group2567 (Lens.validPlan p)
  simp only [C,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 5),Nat.add_zero] at b
  change 49 + Joint.paid F 5 + Joint.paid F 6 + Joint.margin F 1 + _ + Joint.margin F 4 + _ ≤
    kept F + _ + _ + _ + _ at q
  omega

theorem eitherThree (p : Valid F) (h : affected F ⊆ [2,5,6] ∨ affected F ⊆ [2,6,7]) :
    78 ≤ F.length := by
  rcases h with v|v
  · have := block256 p v;have := activeBound p (k:=5) (by decide);omega
  have := block267 p v;have := activeBound p (k:=6) (by decide);omega
end
end MC.Cut.Strip.Fold.Triad.Physical
