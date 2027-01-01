import JointCells
import KeyResult
import Lift34

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoHoles (aux2)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- Every unrestricted circuit builds at least 34 distinct non-input projected values. -/
theorem overCost34 (ok : Computes F) : over F + 34 ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨_,G,p,c,d,l,h,t,_⟩ := ExactCharge.thirteen ok (by omega)
  exact TwoGap.Shear.noCompact33 p c d l h (TwoGap.Shear.compactFixed t)

theorem jointPrices34 (ok : Computes F) :
    over F + 34 ≤ (F.filter charged).length ∧
    over F + 48 ≤ visible F ∧ 51 ≤ visible F + (F.filter aux2).length := by
  have := overCost34 ok
  have := (table ok).1
  have := visiblePartition F
  refine ⟨by omega,by omega,?_⟩
  apply Nat.le_of_not_gt
  intro n
  have := (floorFifty ok (by omega)).charge
  omega

theorem visible48 (ok : Computes F) : over F + 48 ≤ visible F := (jointPrices34 ok).2.1

theorem clean56AtLeast77 (ok : Computes F) (cl : Clean F [5,6]) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro l
  have := (quiet56At76 ok (by omega) cl).1.charge
  have := overCost34 ok
  omega

/-- Exact minima of the two projection counts, attained simultaneously. -/
theorem optimalProjection :
    (∀ F, Computes F → over F + 34 ≤ (F.filter charged).length ∧ over F + 48 ≤ visible F) ∧
    (∃ F, Computes F ∧ (F.filter charged).length = over F + 34 ∧ visible F = over F + 48) :=
  ⟨fun _ h => ⟨overCost34 h,visible48 h⟩,attainable34⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior
