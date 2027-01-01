import FiveSlots

/-! Combinatorial part of the forward calculation. A digit is the number
of independent unary rows added at a slot, including its pivot if present.
The finite AES incidence facts used as hypotheses are checked separately.
-/
namespace MC.Slots
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def addF (x : Nat) (xs : Masks) : Bool :=
  xs.all (fun y => decide (size (x &&& y) ≤ 1)) &&
  xs.all (fun y => xs.all fun z => (y == z) || decide (2 ≤ size (x ^^^ y ^^^ z)))

def shapes := collect addF (domain 2)

def digits : Nat → Nat → List Masks
 | 0, _ => [[]]
 | n+1, first => (List.range 5).flatMap fun a =>
    if first ≤ a then (digits n a).map (a :: ·) else []

def value (a : Masks) (i : Nat) := a[i]?.getD 0
def positive (a : Masks) (i : Nat) := decide (value a i ≥ 2)
def strong (a : Masks) (i : Nat) := decide (value a i ≥ 3)

def basic (a : Masks) (x : Nat) : Bool :=
  let b := bits x
  let high := (b.filter (strong a)).length
  !(b.all (positive a)) ||
    (decide (high ≤ 1) && (size x != 2 || !(b.any (fun i => value a i == 4))))

def edge (xs : Masks) (i j : Nat) := xs.contains ((1 <<< i) ||| (1 <<< j))
def center (a xs : Masks) (i : Nat) : Bool :=
  let adj := positions.filter (fun j => strong a j && edge xs i j)
  if positive a i then decide (adj.length ≤ 1)
  else decide (adj.length ≤ 2) &&
    (value a i == 0 || decide (adj.length ≤ 1) || !(adj.any fun j => value a j == 4))

def smallForest (a xs : Masks) : Bool :=
  let es := xs.filter fun x => size x == 2 && (bits x).all (positive a)
  es.all fun x => es.all fun y => es.all fun z =>
    x == y || y == z || x == z || size (x ||| y ||| z) == 5

def allIn (xs sub : Masks) : Bool := sub.all (fun x => xs.contains x)

/-- Three residual families, in sorted slot order. The first uses a
four-cycle, the second a pair of edges and a triple with common center,
and the last a triple with two separate high neighbors. -/
def residual (a xs : Masks) : Bool :=
  if a == [1,2,2,3,4] then !(allIn xs [3,5,10,12])
  else if a == [1,3,3,3,4] then
    !(allIn xs [3,5,25] || allIn xs [3,9,21] || allIn xs [5,9,19])
  else if a == [2,2,3,3,4] then
    !(allIn xs [5,10,19] || allIn xs [9,6,19])
  else true

def localOK (a xs : Masks) : Bool :=
  (a.filter (· == 4)).length ≤ 1 &&
  xs.all (basic a) && positions.all (center a xs) &&
  smallForest a xs && residual a xs

def forwardTest : Bool :=
  (digits 5 0).all fun a => shapes.all fun xs =>
    decide (a.sum + xs.length ≤ 16) || !(localOK a xs)

theorem checkF : forwardTest = true := by native_decide

theorem forward_count {a xs : Masks}
    (gains : a ∈ digits 5 0)
    (sub : xs.Sublist (domain 2))
    (incidence : Built addF xs)
    (localFacts : localOK a xs = true) :
    a.sum + xs.length ≤ 16 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checkF a gains) xs
    (complete sub incidence)
  simpa [localFacts] using h

theorem forward_exclusion {a xs : Masks}
    (gains : a ∈ digits 5 0)
    (sub : xs.Sublist (domain 2))
    (incidence : Built addF xs)
    (localFacts : localOK a xs = true)
    (spanning : 5 + (32 - 20) ≤ a.sum + xs.length) : False := by
  have := forward_count gains sub incidence localFacts
  omega

#print axioms MC.Slots.forward_count
#print axioms MC.Slots.forward_exclusion
end MC.Slots
