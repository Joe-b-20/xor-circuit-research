import CoreCatalog
namespace MC.SixBall
open MC.Short MC.Distance MC.Ten
set_option maxHeartbeats 11000000
set_option maxRecDepth 10000

abbrev Item := Mask × Mask × Mask
def pack (x : Mask) : Item := (x,mix x,stamp x)
def part (a b : Item) : Mask × Mask := (a.1 &&& b.1,a.2.1 &&& b.2.1)
def size (z : Mask × Mask) := wt z.1 + wt z.2
@[noinline] def planeTest (T : List Item) :=
  T.all fun a => T.all fun b =>
    let p := part a b
    a.2.2 == b.2.2 || size p != 6 ||
    T.all fun c => part a c != p || part b c != p ||
      a.2.2 == c.2.2 || b.2.2 == c.2.2 || a.2.2 ^^^ b.2.2 == c.2.2

theorem planeOK : planeTest (catalog.map pack) = true := by native_decide
#print axioms MC.SixBall.planeOK
end MC.SixBall
