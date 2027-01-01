import PlaneData
namespace MC.Plane
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, BEq, Repr
def Four.list (X : Four) := [X.a,X.b,X.c,X.d]
def Four.map (f : Nat → Nat) (X : Four) := Four.mk (f X.a) (f X.b) (f X.c) (f X.d)
def tag (i : Nat) := 1 <<< (i % 16)
def atom (x : Nat) : Bool := x &&& (x-1) == 0
def triple (K : Four) := K.a ^^^ K.b ^^^ K.c ^^^ K.d
def test (T P N : Four) (tap : Bool) : Bool :=
  let a := tag P.a ^^^ (if tap then tag T.a else 0)
  let b := tag P.b ^^^ (if tap then tag T.b else 0)
  let c := tag P.c ^^^ (if tap then tag T.c else 0)
  let d := tag P.d ^^^ (if tap then tag T.d else 0)
  let n := Four.map tag N
  let s := triple n
  atom (s ^^^ n.a ^^^ a ^^^ b) && atom (s ^^^ n.b ^^^ b ^^^ c) &&
  atom (s ^^^ n.c ^^^ c ^^^ d) && atom (s ^^^ n.d ^^^ d ^^^ a)

def stamp (xs : List Nat) :=
  xs.foldl (fun a x => a * 8 + xs.idxOf x) 0
def hints (T P : Four) := (values[stamp (T.list ++ P.list)]?).getD 0
def atStep (x j : Nat) := (x >>> (4*j)) &&& 15
def bound (T P : Four) (j : Nat) := atStep (hints T P) j
def fresh : List Nat → List Nat → Nat
  | [], _ => 0
  | x::xs, s => (if x ∈ s then 0 else 1) + fresh xs (x::s)
def gain (T P N : Four) := fresh N.list (T.list ++ P.list)
def tapped (j : Nat) := j == 1 || j == 3 || j == 4

def upper (T P N : Four) : Bool :=
  let x := hints T P
  let y := hints T N
  let u := gain T P N
  let a := test T P N false
  let b := test T P N true
  (decide (T ≠ P) || decide (fresh T.list [] ≤ atStep x 0)) &&
  (!a || decide (T ≠ N) || decide (atStep x 7 ≤ 8)) &&
  (List.range 7).all fun j =>
    let q := atStep x j
    q == 0 || !(if tapped j then b else a) || decide (q+u ≤ atStep y (j+1))

def localCheck (T P N : Four) : Bool :=
  (!test T P N false && !test T P N true) || upper T P N

def endCheck : List Nat → Bool
  | [a,b,c,d,e,f,g,h,i,j,k,l] => localCheck ⟨a,b,c,d⟩ ⟨e,f,g,h⟩ ⟨i,j,k,l⟩
  | _ => false

def casesOf : Nat → Nat → List Nat → Bool
  | 0, _, rev => endCheck rev.reverse
  | n+1, m, rev => (List.range (m+1)).all fun i => casesOf n (max m (i+1)) (i::rev)

theorem verified : casesOf 12 0 [] = true := by native_decide
end MC.Plane
