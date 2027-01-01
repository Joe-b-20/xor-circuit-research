import GateRoot
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
def subsum : List (Nib × Mask) → Nib → Mask
  | [], _ => 0
  | (s,x)::xs, k => (if s &&& k = 0 then 0 else x) ^^^ subsum xs k
def edge (g : Gate) := if Triple.quiet g.1 then g.1 else g.2
def tail (g : Gate) := if Triple.quiet g.1 then g.2 else g.1
def labels (F : List Gate) := (F.filter Seventh.incoming).map edge
end MC.Cut.Strip.Fold.Triad.Exterior
