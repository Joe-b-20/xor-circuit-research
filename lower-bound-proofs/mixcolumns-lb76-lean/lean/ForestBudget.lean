import HighBundle
import SixAny
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical TwoHoles
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- No cap on routed cost. Together the two paid stages and the indicator
for stage four can occupy at most one slot. -/
theorem oneSlot (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3]) :
    charge12 F ≤ 1 := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨L,U,w,ind,a,b,c,d,len,k⟩ := topPaths p l s h
  exact sixAny (L:=L) p l s h w ind a b c d len k

theorem at76 (ok : Computes F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) :
    97 ≤ routedCost F ∧ 21 + Routes.absent F ≤ Routes.repeats F ∧
    charge12 F ≤ 1 ∧ 2 ∈ branchBlocks F ∧
    ∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → 90 ≤ Bundle.totalCost Q := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  obtain ⟨a,b⟩ := route97 ok l s
  exact ⟨a,b,oneSlot p l sub,(anyRouting76 p l s).2.1,bundle90 p l sub⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
