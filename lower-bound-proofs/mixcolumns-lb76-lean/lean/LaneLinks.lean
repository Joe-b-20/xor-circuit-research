import LaneSites
import PairDeficit
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

def catalogue (t : Bool) := (Std.HashSet.ofList ((atlas t).map fun A => (A.1,A.2.1))).toList

def separated (t : Bool) :=
  let Q := catalogue t
  let B := Std.HashSet.ofList (pairs (core t))
  Q.all fun x => Q.all fun y =>
    x.1 == y.1 || x.1 == prevSite t y.1 || y.1 == prevSite t x.1 ||
    !B.contains (x.2 ^^^ y.2)

theorem separateOK (t : Bool) : separated t = true := by cases t <;> native_decide
end MC.Lane
