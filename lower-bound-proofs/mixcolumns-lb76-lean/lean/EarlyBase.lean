import GatePath
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports Core.Trim
def early (F : List Gate) (L : List (Nib × Mask)) := ∀ a ∈ L,
    (a.1 &&& 1 ≠ 0 → stamp F a.2 < stamp F (row 2)) ∧
    (a.1 &&& 2 ≠ 0 → stamp F a.2 < stamp F (row 10)) ∧
    (a.1 &&& 4 ≠ 0 → stamp F a.2 < stamp F (row 18)) ∧
    (a.1 &&& 8 ≠ 0 → stamp F a.2 < stamp F (row 26))
end MC.Cut.Strip.Fold.Triad.Exterior
