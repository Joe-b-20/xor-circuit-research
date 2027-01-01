import RankMatrix
namespace MC.Cut.Strip.RankEdit
open Kind
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
theorem firstRate : ∀ u : Nib, u ≠ 0 → ∀ v : Nib,
    priceTrial Kind.first u v (if ev u then 7 else 6) := by native_decide
end MC.Cut.Strip.RankEdit
