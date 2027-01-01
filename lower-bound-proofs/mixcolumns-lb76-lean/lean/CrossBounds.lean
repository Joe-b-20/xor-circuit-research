import Shape95
import StageCross
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

theorem bill23456 (p : Valid F) (h : affected F ⊆ [0,7]) :
    kept F + Bundle.size (plan F) 2 + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 5 + Bundle.size (plan F) 6 + (F.filter (activePair 0 0)).length + 4 ≤
      F.length + Joint.paid F 0 := by
  have s : [2,3,4,5,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 0 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  omega

theorem bill3456 (p : Valid F) (h : affected F ⊆ [0,7]) :
    kept F + Bundle.size (plan F) 3 + Bundle.size (plan F) 4 + Bundle.size (plan F) 5 + Bundle.size (plan F) 6 + (F.filter (activePair 0 1)).length + 4 ≤
      F.length + Joint.paid F 0 + Joint.paid F 1 := by
  have s : [3,4,5,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega

theorem bill0156 (p : Valid F) (h : affected F ⊆ [3,7]) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 + Bundle.size (plan F) 5 + Bundle.size (plan F) 6 + (F.filter (activePair 2 3)).length + 4 ≤
      F.length + Joint.paid F 2 + Joint.paid F 3 := by
  have s : [0,1,5,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 2 3 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (3:Nat) ≠ 2),Nat.add_zero] at b
  omega

theorem bill0126 (p : Valid F) (h : affected F ⊆ [3,7]) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 + Bundle.size (plan F) 2 + Bundle.size (plan F) 6 + (F.filter (activePair 3 4)).length + 4 ≤
      F.length + Joint.paid F 3 + Joint.paid F 4 := by
  have s : [0,1,2,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 3 4 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (4:Nat) ≠ 3),Nat.add_zero] at b
  omega

theorem bill0157 (p : Valid F) (h : affected F ⊆ [2,3,6]) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 + Bundle.size (plan F) 5 + Bundle.size (plan F) 7 + (F.filter (activePair 2 3)).length + 4 ≤
      F.length + Joint.paid F 2 + Joint.paid F 3 := by
  have s : [0,1,5,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 2 3 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (3:Nat) ≠ 2),Nat.add_zero] at b
  omega

theorem last07 (p : Valid F) (h : affected F ⊆ [0,7]) : 78 ≤ F.length := by
  have x := bill23456 p h
  have y := bill3456 p h
  have z := activeBound p (k:=0) (by decide)
  have t := Multi.adjacent p (i:=0) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 0 = 25 by decide,show (0+1)%8=1 by decide] at t
  rw [single] at x
  apply Bundle.Stage.cross07 (validPlan p)
  · change kept F + _ + _ + _ + _ + _ + 19 ≤ F.length + Joint.paid F 0;omega
  change kept F + _ + _ + _ + _ + 29 ≤ F.length + Joint.paid F 0 + Joint.paid F 1;omega

theorem last37 (p : Valid F) (h : affected F ⊆ [3,7]) : 78 ≤ F.length := by
  have x := bill0156 p h
  have y := bill0126 p h
  have z := Multi.adjacent p (i:=2) (by decide)
  have t := Multi.adjacent p (i:=3) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 2 = 28 by decide,show (2+1)%8=3 by decide] at z
  rw [Multi.pair_eq,show Multi.requirement 3 = 28 by decide,show (3+1)%8=4 by decide] at t
  apply Bundle.Stage.cross37 (validPlan p) (boosted (validPlan p))
  · change kept F + _ + _ + _ + _ + 32 ≤ F.length + Joint.paid F 2 + Joint.paid F 3;omega
  change kept F + _ + _ + _ + _ + 32 ≤ F.length + Joint.paid F 3 + Joint.paid F 4;omega
end
end MC.Cut.Strip.Fold.Triad.Physical
