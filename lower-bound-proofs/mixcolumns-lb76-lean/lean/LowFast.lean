import Std
namespace MC.MixedCheck
abbrev V := BitVec 8
variable {a b t y : V}
def goals : List V := [227,214,188,121]
def seeds : List V := [0,1,2,4,8,16,32,64,128,3,5,6,9,10,12,48,80,96,144,160,192]
def odd (x : V) : Bool := (x ^^^ (x >>> 1) ^^^ (x >>> 2) ^^^ (x >>> 3)) &&& 16 != 0
def found (W : List V) (x : V) := W.any fun y => W.contains (x ^^^ y)
def prune (pool : List V) (R : List V) :=
  let W := pool.filter fun x => !R.contains x
  R.filter fun t => !found W t
def obstruction (T : List V) (z : V) : List V :=
  let R := T.filter fun x => odd x && x != z && !seeds.contains x
  Nat.repeat (prune (seeds ++ T)) 6 R
def check (T : List V) (z : V) : Bool :=
  let O := obstruction T z
  goals.any (fun x => O.contains x) &&
    O.all fun t => odd t && t != z && !seeds.contains t &&
      !(found ((seeds ++ T).filter fun x => !O.contains x) t)
def tight (a b : V) :=
  let T := a :: b :: goals
  goals.filter fun x => !((seeds ++ T).contains (x ^^^ a)) && !((seeds ++ T).contains (x ^^^ b))
def run (a b : V) : Bool :=
  let T := a :: b :: goals
  decide (2 ≤ (tight a b).length) || (0 :: T).all (check T)
theorem result : ∀ a b : V, run a b := by native_decide
end MC.MixedCheck
