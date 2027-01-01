import RankMatrix
namespace MC.Cut.Strip.RankEdit
open Kind
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
theorem oddRate : ∀ u : Nib, u ≠ 0 → ¬ev u → ∀ v : Nib,
    priceTrial Kind.diag u v 6 := by native_decide
end MC.Cut.Strip.RankEdit
