import No035
import No037
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
/-- At the 76-gate, 95-charge boundary, the entire excess from nonlocal
    projections is concentrated in the first three blocks. -/
theorem only023 (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    affected F = [0,2,3] := by
  have h := (at95 p.valid l c).2.2.2.2.1
  obtain ⟨A,m,b,_⟩ := (threeAt95 p l c).1
  simp [threeSets] at m
  rcases m with rfl|rfl|rfl
  · have ord : ∀ D : Nat → Bool, (blocks.filter D).length = 3 →
        blocks.filter D ⊆ [0,2,3] → blocks.filter D = [0,2,3] := by
      intro D
      unfold blocks
      simp only [List.filter_cons,List.filter_nil]
      cases D 0 <;> cases D 2 <;> cases D 3 <;> cases D 5 <;> cases D 6 <;> cases D 7 <;> decide
    exact ord _ (edge95 p.valid (by omega) c).1 b
  · exact (Fifth.no035 p.valid h l b).elim
  · exact (Seventh.no037 p.valid h l b).elim

theorem otherAt76 (p : Core.Least F) (l : F.length ≤ 76) (s : affected F ≠ [0,2,3]) :
    96 ≤ routedCost F ∧ 20 ≤ Routes.repeats F := by
  have := Drop.charge95all p.valid (by omega)
  have : routedCost F ≠ 95 := fun e => s (only023 p l e)
  have := Routes.balance F
  omega

#print axioms only023
#print axioms otherAt76
end
end MC.Cut.Strip.Fold.Triad.Physical
