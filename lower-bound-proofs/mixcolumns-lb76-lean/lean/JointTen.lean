import NoPure
import InjectCount
import NibThree
import RookBound
import SecondPure
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- The side lower bounds add. No restriction on sharing of the helpers
    or on which of the two projections their ancestors were chosen for. -/
theorem jointTen (p : Valid F) : 10 ≤ (F.filter Triple.helper).length := by
  apply Nat.le_of_not_gt
  intro l
  have nine : (F.filter Triple.helper).length ≤ 9 := by omega
  have a := noPure p (.inl ⟨rfl,rfl⟩) nine
  have b := noPure p (.inr ⟨rfl,rfl⟩) nine
  obtain ⟨U,h,k⟩ := injectCount p a b
  have j := threeInject p
  have n := pureSize F (.inl ⟨rfl,rfl⟩)
  have z := lowNeeded p a b U h
  exact MC.Bipolar.rookBound (by omega : U.length ≤ 6) z.1 z.2

theorem joint26 (p : Valid F) : 26 ≤ (F.filter Triple.live).length := by
  have := jointTen p
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

theorem joint37 (p : Valid F) : 37 ≤ LastPressure.pressure F := by
  unfold LastPressure.pressure
  have := joint26 p
  have := Triple.eleven p
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
