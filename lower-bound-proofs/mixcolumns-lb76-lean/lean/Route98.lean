import NoLightPlan
import BranchAt98
import GiftExact
import NarrowClosure
import ThreeCost

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- Equality in the old route bound forces saturation, which is impossible
    at physical size 76, irrespective of the number of affected blocks. -/
theorem strictPressure (ok : Computes F) (l : F.length ≤ 76) :
    89 + 2 * (affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have := Trail.pressure p
  have n : routedCost F ≠ 88 + 2 * (affected F).length + (branchBlocks F).length :=
    fun h => QuietRoutes.noSaturation ok l (equalityCase p h)
  omega

theorem routed98 (ok : Computes F) (l : F.length ≤ 76) :
    F.length = 76 ∧ 98 ≤ routedCost F ∧ 22 + Routes.absent F ≤ Routes.repeats F := by
  have t := strictPressure ok l
  have a := triangleFour ok l
  have v : 98 ≤ routedCost F := by
    by_cases c : routedCost F ≤ 98
    · have := List.length_pos_of_mem (exactFour ok l c).2.1
      omega
    omega
  have := Routes.balance F
  have := MC.unrestricted76 ok
  exact ⟨by omega,v,by omega⟩

theorem through97 (ok : Computes F) (r : routedCost F ≤ 97) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro h
  have := (routed98 ok (by omega)).2.1
  omega

theorem net21 (ok : Computes F) (r : Routes.repeats F ≤ 21 + Routes.absent F) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro h
  have := (routed98 ok (by omega)).2.2
  omega

theorem at98 (ok : Computes F) (l : F.length ≤ 76) (c : routedCost F = 98) :
    (affected F).length = 4 ∧ branchBlocks F = [2] ∧
    (5 ∈ affected F ∧ Clean F [6] ∨ 6 ∈ affected F ∧ Clean F [5]) := by
  obtain ⟨n,t,_⟩ := exactFour ok l (by omega)
  have := List.length_pos_of_mem t
  have := strictPressure ok l
  have e : (branchBlocks F).length = 1 := by omega
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp e
  refine ⟨n,?_,cleanShort ok l (by omega)⟩
  rw [h] at t ⊢
  rw [List.mem_singleton.mp t]

/-- Necessary conditions stated directly on the unrestricted input circuit. -/
theorem endpoint98 (ok : Computes F) (l : F.length ≤ 76) :
    F.length = 76 ∧ 4 ≤ (affected F).length ∧
    twoOf (affected F) 0 3 7 ∧ twoOf (affected F) 2 5 6 ∧
    98 ≤ routedCost F ∧ 22 + Routes.absent F ≤ Routes.repeats F ∧
    89 + 2 * (affected F).length + (branchBlocks F).length ≤ routedCost F ∧
    (¬safe F [] ∨ 6 + over F ≤ debt F []) ∧
    34 + Hybrid.saved (Hybrid.canonical F) F ≤ F.length ∧
    Hybrid.saved (Hybrid.canonical F) F ≤ 42 := by
  obtain ⟨e,a,b⟩ := routed98 ok l
  obtain ⟨c,d⟩ := triangles76 ok l
  have h := (Hybrid.universal ok).2
  exact ⟨e,triangleCount c d,c,d,a,b,strictPressure ok l,necessaryExits ok l,h,by omega⟩

#print axioms endpoint98
end
end MC.Cut.Strip.Fold.Triad.Core
