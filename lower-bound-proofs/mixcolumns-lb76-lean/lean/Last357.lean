import TailProject
import TailAccount
import TailCheck

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens
set_option maxHeartbeats 2400000
variable {F : List Gate}

/-- Equality at 77 would leave twelve charged gates for the tail
projection. Its eight required values need at least five more helpers. -/
theorem last357 (p : Valid F) (h : affected F ⊆ [3,5,7]) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro e
  have n := Tail.narrow p h (by omega)
  have c := Tail.thirteen p n MC.Tail.lower
  have k := bill357 p h Tail.keep (fun _ _ q => Tail.kept q)
  have d := Bundle.Stage.charge012 (validPlan p) (boosted (validPlan p))
  simp only [show (plan F).root = F from rfl] at d
  have a : 28 ≤ (F.filter (Multi.involved 3)).length :=
    Multi.adjacent p (by decide : 3 ∈ positions)
  rw [Multi.pair_eq,show (3+1)%8 = 4 by decide] at a
  omega

end MC.Cut.Strip.Fold.Triad.Physical
