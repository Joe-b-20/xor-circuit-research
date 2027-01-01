import MixedBasics
namespace MC.Side.Optimal.Check
abbrev N := BitVec 4
abbrev Triple := N × N × N

def triples (h : List Val) : List Triple :=
  let S := base ++ targets ++ h
  S.flatMap fun a => S.filterMap fun b =>
    if low a != 0 && low b != 0 && low (a ^^^ b) != 0 && S.contains (a ^^^ b)
    then some (low a, low b, low (a ^^^ b))
    else none

structure Data where
  ls : List N
  ts : List Triple

def data (h : List Val) : Data := ⟨h.map low, triples h⟩

def near (a b : List N) :=
  let extra := a.filter fun x => !(b.contains x)
  extra.all fun x => extra.all fun y => x == y

def pairs (a b : List N) : List (N × N) :=
  if near a b then
    a.flatMap fun y => b.filterMap fun x =>
      if x ≠ y ∧ (x :: a).Perm (y :: b) then some (x,y) else none
  else []

def intersection (a b : Data) := a.ts.filter b.ts.contains

def units : List N := [1,2,4,8]

def cap (T : List Triple) : Nat → List N
| 0 => units
| n+1 =>
  let U := cap T n
  T.foldl (fun V t =>
    if V.contains t.1 && V.contains t.2.1 && !(V.contains t.2.2)
    then t.2.2 :: V else V) U

def possible (T : List Triple) :=
  let C := cap T 8
  !(units.all C.contains && T.all (fun t =>
      !(C.contains t.1 && C.contains t.2.1) || C.contains t.2.2)) ||
    targets.all (fun t => C.contains (low t))

def neighbors (a : Data) :=
  (table.map data).flatMap fun b =>
    let p := pairs a.ls b.ls
    if !p.isEmpty && possible (intersection a b) then p else []

def check (a : Data) :=
  let s := neighbors a
  s.all fun p =>
    s.all (fun q => q == p) &&
    a.ts.all fun t => !(t.1 == p.1 && t.2.1 == p.2) && !(t.1 == p.2 && t.2.1 == p.1)

def verified (rows : List (List Val)) := (rows.map data).all check

end MC.Side.Optimal.Check
