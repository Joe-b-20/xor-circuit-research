import MarkTable
import MarkRank
namespace MC.PairRank
open MC.Sharing MC.Mark MC.Innovations MC.Short
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000
def base (xs : Word) := xs.headD 0
def differences (xs : Word) := xs.tail.map (base xs ^^^ ·)
def extras (xs ys : Word) (m : Option Mask) :=
  match m with
  | none => []
  | some v => [base xs ^^^ base ys ^^^ v]
def raw (xs ys : Word) (m : Option Mask) :=
  differences xs ++ differences ys ++ extras xs ys m

def shrink : Word → Word
  | [] => []
  | v::vs =>
    let tail := shrink vs
    if (sums tail).contains v then tail else v::tail

def acceptable (xs ys : Word) (m : Option Mask) :=
  decide ((shrink (raw xs ys m)).length ≤ if m.isSome then 4 else 5)

abbrev Index := Std.HashMap Mask Mask
def index (L : List (Mask × Mask)) := Std.HashMap.ofList L
def shared (L : List (Mask × Mask)) :=
  let D := make L
  let I := index L
  let high := D.toList.filter (fun p => 2 < p.2.length)
  let more := D.toList.filter (fun p => 1 < p.2.length)
  (L.all fun p => I[p.1]? == some p.2) &&
    high.all fun p => more.all fun q =>
      decide (p.2.length + q.2.length < 6) ||
      acceptable (p.2.take 4) (q.2.take 4) I[p.1 ^^^ q.1]?

theorem table : shared (tagged false) = true := by native_decide
#print axioms MC.PairRank.table
end MC.PairRank
