import Shear
import GateFront
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
def key (x : Mask) := x &&& (stripe 0 ||| stripe 3 ||| stripe 7)
def roots (F : List Gate) :=
  ((F.filter (fun g => !Triple.quiet (val g) && !Seventh.incoming g)).map val ++
    inputs.filter (fun x => !Triple.quiet x)).map key
end MC.Cut.Strip.Fold.Triad.Exterior
