import JointResult
namespace MC.Cut.Strip.Twelve
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
variable {F G : List Gate} {J : Word} {g : Gate} {x : Mask}
abbrev V := BitVec 7
abbrev T := BitVec 4
abbrev Nodes := List (V × T)
def free (x : V) := x == 1 || x == 2 || x == 4 || x == 8 || (x &&& 15) == 0
def cheap (x : V) :=
  let b := x &&& 15
  b == 0 || b == 1 || b == 2 || b == 4 || b == 8 ||
  x == 3 || x == 5 || x == 6 || x == 9 || x == 10 || x == 12
def legal (L : Nodes) := L.all (fun p => cheap p.1 ||
   L.any (fun q => decide (q.2 < p.2) && (free (p.1 ^^^ q.1) ||
     L.any (fun r => decide (r.2 < p.2) && p.1 == q.1 ^^^ r.1))))
def diag (x : V) := (x == 51 || x == 85 || x == 102 || x == 25 || x == 42 || x == 76 || x == 127)
end MC.Cut.Strip.Twelve
