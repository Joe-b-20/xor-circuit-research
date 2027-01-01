import RouteGoal
namespace MC.Cut.Strip.Supply
open Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 25000
-- A response has four output bits and three coordinates for an even nibble.
-- The free upper responses come from the three requested duplicated signals.
def lowSet : List V := [1,2,4,8]
def raw (a b c : V) := [1,2,4,8,a,b,c]
def top (x : V) := (x &&& 15) == 0 && x != 0
def lower (x : V) := x == 3 || x == 5 || x == 6 || x == 9 || x == 10 || x == 12 || x == 15
def target : List V := [30,61,107,71]
def ok3 (f : V → Bool) (a b c : V) := f a && f b && f c && a < b && b < c && a ^^^ b != c
def together (a b c : V) (N : Nodes) :=
  let I := raw a b c
  N.all fun p =>
    (I.any fun x => I.contains (p.1 ^^^ x)) ||
    N.any (fun q => decide (q.2 < p.2) && (I.contains (p.1 ^^^ q.1) ||
       N.any fun r => decide (r.2 < p.2) && p.1 == q.1 ^^^ r.1))
end MC.Cut.Strip.Supply
