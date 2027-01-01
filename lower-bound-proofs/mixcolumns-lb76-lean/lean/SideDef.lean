import Complete94
import SpecialRank
import SideCore
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes

def live (g : Gate) := act (val g) && !feed g
def face (i : Nat) (x : Mask) := nib 7 x ++ nib i x
def aux (i : Nat) (g : Gate) := live g && !(MC.Side.base ++ MC.Side.targets).contains (face i (val g))

end MC.Cut.Strip.Fold.Triad.Triple
