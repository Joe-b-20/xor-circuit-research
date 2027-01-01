import SixFormation
import SixBalance

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
noncomputable section
variable {F : List Gate}

theorem paid036 (p : Core.Least F) (h : Saturated F) (s : affected F ⊆ [0,3,6]) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨a,b⟩ := Six.force036 p.valid h (by omega) s
  exact b (fun _ => Six.pairs p a)

def threeSets : List (List Nat) := [[0,2,3],[0,3,5],[0,3,7]]

theorem threeAt95 (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    matchesSet (affected F) threeSets ∧ [0,3] ⊆ affected F ∧ 6 ∉ affected F := by
  have table : ∀ A ∈ fourSets, ¬ A ⊆ [0,3,6] → A ∈ threeSets ∧ 6 ∉ A := by native_decide
  obtain ⟨⟨A,m,t,u⟩,b⟩ := fourAt95 p.valid l c
  have h := (at95 p.valid l c).2.2.2.2.1
  obtain ⟨w,z⟩ := table A m (fun e => by have := paid036 p h (t.trans e);omega)
  exact ⟨⟨A,w,t,u⟩,b,fun e => z (t e)⟩

theorem higherIfSix (p : Core.Least F) (l : F.length ≤ 76) (m : 6 ∈ affected F) :
    96 ≤ routedCost F ∧ 20 ≤ Routes.repeats F := by
  have t := Drop.charge95all p.valid (by omega)
  have q : routedCost F ≠ 95 := fun e => (threeAt95 p l e).2.2 m
  have := Routes.balance F
  omega
#print axioms threeAt95
#print axioms higherIfSix
end
end MC.Cut.Strip.Fold.Triad.Physical
