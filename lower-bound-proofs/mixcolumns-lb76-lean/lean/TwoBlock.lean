import FreeReach
namespace MC.Side
namespace TwoBlock
set_option maxHeartbeats 0
variable {x y t : Val} {a b : BitVec 4} {D R : List Val}

def plane (a b : BitVec 4) := targets.filter fun t =>
  [0,a,b,a ^^^ b].contains (t.extractLsb' 0 4)

def possible (x y : Val) (R : List Val) (v : Val) :=
  v == x || v == y || base.contains v || (targets.contains v && !R.contains v)
def locked (x y : Val) (R : List Val) (t : Val) :=
  !possible x y R (x ^^^ t) && !possible x y R (y ^^^ t)
def required (x y : Val) := targets.filter fun t => locked x y [t] t

def shrink (x y : Val) : Nat → List Val → List Val
| 0,R => R
| k+1,R =>
  let Q := R.filter (locked x y R)
  if Q.length = R.length then R else shrink x y k Q

def blocked (x y : Val) (P : List Val) :=
  let R := shrink x y 8 (targets.filter fun t => !P.contains t)
  !R.isEmpty && R.all fun t => !P.contains t && targets.contains t && locked x y R t

def search (x y : Val) :=
  let M := required x y
  (M.length > 3 : Bool) || ((List.range 16).all fun i => (List.range 16).all fun j =>
    let P := plane (BitVec.ofNat 4 i) (BitVec.ofNat 4 j)
    !(M.all P.contains) || blocked x y P)

theorem checked : ∀ x y : Val, search x y = true := by native_decide
theorem size : ∀ a b : BitVec 4, (plane a b).length ≤ 3 := by native_decide

end TwoBlock
end MC.Side
