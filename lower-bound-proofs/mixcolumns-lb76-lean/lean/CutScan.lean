import CutRates
namespace MC.Cut
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
abbrev Mat := Nib × Nib × Nib × Nib
abbrev Tile := List (Nib × Nib)
def add (x y : Nib) (m : Mat) : Mat :=
  ( (if x.getLsbD 0 then y else 0) ^^^ m.1,
    (if x.getLsbD 1 then y else 0) ^^^ m.2.1,
    (if x.getLsbD 2 then y else 0) ^^^ m.2.2.1,
    (if x.getLsbD 3 then y else 0) ^^^ m.2.2.2)
def mat (A : Tile) : Mat := A.foldr (fun p m => add p.1 p.2 m) (0,0,0,0)
def entry (x : Nib) (m : Mat) : Nib :=
  if x == 1 then m.1 else if x == 2 then m.2.1 else if x == 4 then m.2.2.1 else m.2.2.2
def atom (x : Nib) := x == 1 || x == 2 || x == 4 || x == 8
def nibs : List Nib := (List.range 16).map (BitVec.ofNat 4)
def order : List Nib := [3,5,6,7,9,10,11,12,13,14,15,1,2,4,8]
def next (x : Nib) (xs : List Nib) (m : Mat) :=
  if atom x && xs.all (fun v => (v &&& x) == 0) then [entry x m] else nibs
def fee (b : Bool) (l r : Dict) := rate false b l + rate true b r
def compat (x y : Nib) := x == 0 || y == 0 || x == y
def base (m : Mat) : Nat :=
  if m == (0,0,0,0) then 0 else
  if compat m.1 m.2.1 && compat m.1 m.2.2.1 && compat m.1 m.2.2.2 &&
     compat m.2.1 m.2.2.1 && compat m.2.1 m.2.2.2 && compat m.2.2.1 m.2.2.2 then 1 else 2
abbrev Price := Dict → Dict → Nat
def scan (f : Price) (goal : Nat) : List Nib → Mat → Dict → Dict → Nat → Bool
  | [],_,l,r,k => decide (goal ≤ k + f l r)
  | x::xs,m,l,r,k =>
    if goal ≤ k + f l r + base m then true else
    (next x xs m).all fun y =>
      if y == 0 then scan f goal xs m l r k
      else scan f goal xs (add x y m) (flag x ||| l) (flag y ||| r) (k+1)
-- One nibble per input bit gives the four responses on output bits.
def sameBit : Mat := (14,13,11,7)
def nextBit : Mat := (9,3,6,12)
def certified (f : Price) (n : Nat) (m : Mat) := scan f n order m 0 0 0
end MC.Cut
