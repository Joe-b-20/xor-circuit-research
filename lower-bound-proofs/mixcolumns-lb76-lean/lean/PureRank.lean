import PureFit
import NibFit
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

theorem pureRank (p : Valid F) (s : Triple.Pair i j) (L : List Gate) (W : Gate → Mask)
    (sub : L ⊆ F) (nd : L.Nodup)
    (cond : ∀ g ∈ L, Triple.helper g ∧ nib j (val g) ≠ 0 ∧ (W g = g.1 ∨ W g = g.2) ∧ nib j (W g) = 0)
    (indep : (nibSums (L.map fun g => nib i (W g))).Nodup) :
    5 + L.length + (P F i j).length ≤ (F.filter Triple.helper).length :=
  pureFit p s L W sub nd cond (fitNib L (fun g => nib i (W g)) (fun g => nib 7 (W g)) indep)

end
end MC.Cut.Strip.Fold.Triad.TwoGap
