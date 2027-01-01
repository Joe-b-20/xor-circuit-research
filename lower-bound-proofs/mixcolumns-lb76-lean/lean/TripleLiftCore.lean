import OddLiftCore
namespace MC.Side.TripleLift
open OddLift (units goals lifts free)
abbrev N := BitVec 4
def low (x : Val) := x.extractLsb' 0 4
def swap (B : List Val) (x : Val) := !B.contains x && B.any fun y => low y == low x
def enabled (a : N) (B : List Val) (x : Val) :=
  OddLift.enabled B x || (low x == a && swap B x)

def search (a : N) (W : List Val) : Nat → List Val → Bool
  | 0,_ => false
  | n+1,B =>
    match W.find? (enabled a B) with
    | some x => search a W n (x::B)
    | none => goals.any (fun x => !B.contains x)

def explore (W : List Val) : Nat → List Val → Bool
  | 0,_ => false
  | n+1,B =>
    match W.find? (OddLift.enabled B) with
    | some x => explore W n (x::B)
    | none => goals.any (fun x => !B.contains x) &&
              W.all fun t => !swap B t || search (low t) W 15 B

def reject (H : List Val) := explore (H ++ goals) 15 free
def test (K : List Val) : Bool :=
  (lifts K).all (fun H => (units ++ goals ++ K).all (fun y => reject ((y ^^^ 16)::H)))
end MC.Side.TripleLift
