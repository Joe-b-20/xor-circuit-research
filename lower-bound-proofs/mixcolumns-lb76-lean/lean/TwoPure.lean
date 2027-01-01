import LowMixed
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short
theorem twoPure {F : List Gate} (p : Routes.Valid F) (s : Plan88 F) : 2 ≤ (F.filter pure2).length := by
  have := LowFacts.earlyTwo p s
  have := LowFacts.split2 F
  omega
end MC.Cut.Strip.Fold.Triad.QuietRoutes
