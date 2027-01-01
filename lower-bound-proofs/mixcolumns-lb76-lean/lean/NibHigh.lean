import NibFit
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

def lowKey (x : Mask) := (nib 0 x,nib 3 x)
def inject7 (g : Gate) := decide (lowKey (val g) ≠ (0,0) ∧
  ((lowKey g.1 = (0,0) ∧ nib 7 g.1 ≠ 0) ∨ (lowKey g.2 = (0,0) ∧ nib 7 g.2 ≠ 0)))

end
end MC.Cut.Strip.Fold.Triad.TwoGap
