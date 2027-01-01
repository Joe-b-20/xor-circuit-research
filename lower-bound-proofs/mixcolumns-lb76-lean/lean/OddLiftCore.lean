import MixedFamily

namespace MC.Side.OddLift

def goals : List Val := [51,102,204,153,62,109,203,151]
def units : List Val := [1,2,4,8]
def free : List Val := units ++ [0,16,32,64,128,112,176,208,224]

def lifts : List Val → List (List Val)
  | [] => [[]]
  | x::xs => (lifts xs).flatMap (fun ys => [x::ys,(x ^^^ 16)::ys])

def enabled (B : List Val) (x : Val) : Bool :=
  !B.contains x && B.any (fun a => B.contains (a ^^^ x))

def search (W : List Val) : Nat → List Val → Bool
  | 0,_ => false
  | n+1,B =>
    match W.find? (enabled B) with
    | some x => search W n (x::B)
    | none => goals.any (fun x => !B.contains x)

def reject (H : List Val) := search (H ++ goals) 15 free

def test (K : List Val) : Bool :=
  (lifts K).all (fun H => (units ++ goals ++ K).all (fun y => reject ((y ^^^ 16)::H)))

end MC.Side.OddLift
