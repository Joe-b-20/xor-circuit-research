import Std

/- A single face with an explicit supply of free vertical offsets. -/
namespace MC.ThinFace

abbrev V := BitVec 8
def T : List V := [51,102,204,153,62,109,203,151]
def start (Y : List (BitVec 4)) : List V :=
  [1,2,4,8] ++ Y.map (fun v => v ++ (0#4))
def active (v : V) := (v &&& 15) != 0
def pair (B : List V) (t : V) : Bool :=
  B.any fun x => B.contains (t ^^^ x)

def enter (B : List V) (t : V) := !B.contains t && pair B t

def close : Nat → List V → List V
| 0, B => B
| n+1, B =>
  match T.find? (enter B) with
  | none => B
  | some t => close n (t::B)

def missing (B : List V) : Bool := T.any (fun t => !B.contains t)
def finish (B : List V) := missing (close 8 B)

def candidates (B : List V) :=
  B.flatMap fun x => (B.filter (fun y => decide (x < y))).map (fun y => x ^^^ y)

def test (B : List V) (f : List V → List V → Bool) : List V → List V → Bool
| [], _ => true
| h::L, D =>
  if !active h || B.contains h || D.contains h then test B f L D
  else f (h::B) D && test B f L (h::D)

def gap (B W : List V) (t : V) := !B.contains t && !pair W t

def last (B D : List V) :=
  let W := B ++ T
  match T.find? (gap B W) with
  | none => test B (fun Q _ => finish Q) (candidates B) D
  | some t => W.all fun x =>
    let h := t ^^^ x
    !active h || W.contains h || D.contains h || !pair B h || finish (h::B)

def scan : Nat → List V → List V → Bool
| 0,B,_ => finish B
| 1,B,D =>
  let Q := close 8 B
  missing Q && last Q D
| n+2,B,D =>
  let Q := close 8 B
  missing Q && test Q (scan (n+1)) (candidates Q) D

def yy : List (BitVec 4) := [3,5,6,9,10,12,15]
def triples := yy.flatMap fun a => yy.flatMap fun b =>
  (yy.filter fun c => decide (a < b ∧ b < c)).map (fun c => [a,b,c])
def reject (Y : List (BitVec 4)) := scan 5 (start Y) []
end MC.ThinFace
