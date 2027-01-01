import LastPressure
import LastFloor
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure
set_option maxHeartbeats 4000000
noncomputable section
variable {F : List Gate}

def remainingSpare (F : List Gate) :=
  if 2 ∈ affected F then spareCount F [5,6,7] 2
  else if 5 ∈ affected F then spareCount F [2,6,7] 5
  else spareCount F [2,5,6] 7

theorem spareBound (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    34 ≤ pressure F ∧ pressure F + remainingSpare F + (if 2 ∈ affected F then 0 else 2) ≤ 37 := by
  refine ⟨pressureMin p.valid,?_⟩
  obtain ⟨P,a,v,t,e⟩ := (at95 p.valid l c).2.2.2.2.1.1
  obtain ⟨k1,k2,k3⟩ := Bundle.Stage.lastFloor v (by omega)
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 2 (by decide)
  have w := e 5 (by decide)
  have x := e 6 (by decide)
  have y := e 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w x y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k1 k2 k3
  obtain ⟨A,m,b,d⟩ := (threeAt95 p l c).1
  simp [threeSets] at m
  rcases m with rfl|rfl|rfl
  · have clean := cleanOf F (by decide : [5,6,7] ⊆ positions) b (by decide)
    have q := LastPressure.limit p.valid (by decide) (by decide) clean 2 (by decide) (by decide)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
    unfold remainingSpare
    simp only [if_pos (d (by decide : 2 ∈ [0,2,3]))]
    omega
  · have clean := cleanOf F (by decide : [2,6,7] ⊆ positions) b (by decide)
    have q := LastPressure.limit p.valid (by decide) (by decide) clean 5 (by decide) (by decide)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
    have s : 2 ∉ affected F := fun m => (by decide : 2 ∉ [0,3,5]) (b m)
    simp only [remainingSpare,if_neg s,if_pos (d (by decide : 5 ∈ [0,3,5]))]
    omega
  · have clean := cleanOf F (by decide : [2,5,6] ⊆ positions) b (by decide)
    have q := LastPressure.limit p.valid (by decide) (by decide) clean 7 (by decide) (by decide)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
    have s : 2 ∉ affected F := fun m => (by decide : 2 ∉ [0,3,7]) (b m)
    have t : 5 ∉ affected F := fun m => (by decide : 5 ∉ [0,3,7]) (b m)
    simp only [remainingSpare,if_neg s,if_neg t]
    omega

theorem lastBound (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    34 ≤ pressure F ∧ pressure F + (if 2 ∈ affected F then 0 else 2) ≤ 37 := by
  obtain ⟨a,b⟩ := spareBound p l c
  exact ⟨a,by omega⟩

#print axioms lastBound
end
end MC.Cut.Strip.Fold.Triad.Physical
