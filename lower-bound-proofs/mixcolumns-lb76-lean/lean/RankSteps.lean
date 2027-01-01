import RankMatrix
namespace MC.Cut.Strip.RankEdit
open Kind
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
theorem stepRate : ∀ u : Nib, u ≠ 0 → ∀ v : Nib,
    priceTrial Kind.step u v (if ev u then 2 else 4) := by native_decide
theorem startRate : ∀ u : Nib, u ≠ 0 → ∀ v : Nib,
    priceTrial Kind.start u v (if ev u then 2 else 4) := by native_decide
end MC.Cut.Strip.RankEdit
