import SeparatedStripes
import FourStripes
import HybridShear
import RootReplay
import HybridChoice
import ReplayCases
import QuietBonus
import Triple36

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.QuietMap

/-- The two lower bounds are combined by replaying the actual schedule.
    Any remaining deficit must be realized through sharing at a later cancellation. -/
theorem accounting {F : List Gate} (ok : Computes F) (h : safe F []) :
    34 + over F ≤ (F.filter charged).length ∧
    48 + over F ≤ visible F ∧
    34 + visible F ≤ F.length + debt F [] ∧
    82 + over F ≤ F.length + debt F [] := by
  have := overCost34 ok
  have := visible48 ok
  exact ⟨by omega,by omega,replayPrice ok h,strongPrice82 ok h⟩

theorem through81 {F : List Gate} (ok : Computes F) (h : safe F [])
    (d : debt F [] ≤ over F) : 82 ≤ F.length := by
  have := strongPrice82 ok h;omega

end MC.Cut.Strip.Fold.Triad.Exterior
