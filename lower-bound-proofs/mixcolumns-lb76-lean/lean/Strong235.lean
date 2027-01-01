import TrioInjection
import Bill235

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Footprint Routes Lens

theorem last235Strong {F : List Gate} (p : Valid F) (h : affected F ⊆ [2,3,5]) : 78 ≤ F.length := by
  have a := Trio.twentyFive p
  have b := Trio.ten p
  have c := bill235 p h
  unfold Trio.mask at b
  omega

end MC.Cut.Strip.Fold.Triad.Physical
