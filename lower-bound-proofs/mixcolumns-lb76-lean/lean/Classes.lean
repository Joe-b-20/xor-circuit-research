import TailBound
import StageIntervals
import SideOpening
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

theorem class02 (p : Valid F) (h : affected F ⊆ [0,2]) :
    82 ≤ F.length := by
  have s : [3,4,5,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean34567 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8 = 1 by decide,show Multi.requirement 0 = 25 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega

theorem class025 (p : Valid F) (h : affected F ⊆ [0,2,5]) :
    77 ≤ F.length := by
  have s : [3,4,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[5])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean3467 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8 = 1 by decide,show Multi.requirement 0 = 25 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega

theorem class026 (p : Valid F) (h : affected F ⊆ [0,2,6]) :
    77 ≤ F.length := by
  have s : [3,4,5,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean3457 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=0) p (by decide)
  rw [Multi.pair_eq,show (0+1)%8 = 1 by decide,show Multi.requirement 0 = 25 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at b
  omega

theorem class23 (p : Valid F) (h : affected F ⊆ [2,3]) :
    81 ≤ F.length := by
  have s : [0,1,5,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 2 3 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean01567 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=2) p (by decide)
  rw [Multi.pair_eq,show (2+1)%8 = 3 by decide,show Multi.requirement 2 = 28 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (3:Nat) ≠ 2),Nat.add_zero] at b
  omega

theorem class236 (p : Valid F) (h : affected F ⊆ [2,3,6]) :
    77 ≤ F.length := by
  have s : [0,1,5,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 2 3 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean0157 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=2) p (by decide)
  rw [Multi.pair_eq,show (2+1)%8 = 3 by decide,show Multi.requirement 2 = 28 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (3:Nat) ≠ 2),Nat.add_zero] at b
  omega

theorem class237 (p : Valid F) (h : affected F ⊆ [2,3,7]) :
    77 ≤ F.length := by
  have s : [0,1,5,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 2 3 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean0156 (validPlan p) (boosted (validPlan p))
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=2) p (by decide)
  rw [Multi.pair_eq,show (2+1)%8 = 3 by decide,show Multi.requirement 2 = 28 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (3:Nat) ≠ 2),Nat.add_zero] at b
  omega

theorem class35 (p : Valid F) (h : affected F ⊆ [3,5]) :
    82 ≤ F.length := by
  have s : [0,1,2,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 3 4 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean01267 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=3) p (by decide)
  rw [Multi.pair_eq,show (3+1)%8 = 4 by decide,show Multi.requirement 3 = 28 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (4:Nat) ≠ 3),Nat.add_zero] at b
  omega

theorem class357 (p : Valid F) (h : affected F ⊆ [3,5,7]) :
    77 ≤ F.length := by
  have s : [0,1,2,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 3 4 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean0126 (validPlan p) (boosted (validPlan p))
  simp only [show (plan F).root = F from rfl] at q
  have a := Multi.adjacent (i:=3) p (by decide)
  rw [Multi.pair_eq,show (3+1)%8 = 4 by decide,show Multi.requirement 3 = 28 by decide] at a
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (4:Nat) ≠ 3),Nat.add_zero] at b
  omega

theorem class05 (p : Valid F) (h : affected F ⊆ [0,5]) :
    78 ≤ F.length := by
  have s : [2,3,4,6,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[5])
    (by decide) (by native_decide) (by decide) 0 0 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean23467 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  rw [single] at b
  have a := activeBound p (k:=0) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  omega

theorem class06 (p : Valid F) (h : affected F ⊆ [0,6]) :
    78 ≤ F.length := by
  have s : [2,3,4,5,7] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[6])
    (by decide) (by native_decide) (by decide) 0 0 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean23457 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  rw [single] at b
  have a := activeBound p (k:=0) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  omega

theorem class07 (p : Valid F) (h : affected F ⊆ [0,7]) :
    77 ≤ F.length := by
  have s : [2,3,4,5,6] ⊆ positions := by decide
  have b := physicalFamily p s (by decide) (cleanOf F s h (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 0 (by native_decide) (by native_decide)
  have q := Bundle.Stage.clean23456 (validPlan p)
  simp only [show (plan F).root = F from rfl] at q
  rw [single] at b
  have a := activeBound p (k:=0) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_true,Nat.add_zero] at b
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
