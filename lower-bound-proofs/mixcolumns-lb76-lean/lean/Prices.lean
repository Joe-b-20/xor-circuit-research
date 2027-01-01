import Collect
namespace MC.Reverse
open MC.Sharing MC.Short MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

inductive K where
  | boundary | helper | pair | other
  deriving DecidableEq
open K

def kind (t : Bool) (x : Mask) : K :=
  if oddMask x then (if x ∈ core t then boundary else helper)
  else if x ∈ pairs (core t) then pair else other
def K.odd (a : K) := a == boundary || a == helper

theorem kindOdd (t : Bool) (x : Mask) : (kind t x).odd = oddMask x := by
  unfold kind K.odd;split <;> split <;> simp_all

theorem kindB (t : Bool) (x : Mask) : kind t x = boundary ↔ x ∈ core t := by
  unfold kind
  by_cases h : x ∈ core t
  · simp [h,boundary_odd t x h]
  · simp [h];split <;> simp_all <;> split <;> simp_all

theorem kindN (t : Bool) (x : Mask) : kind t x = other ↔ known t x = false := by
  unfold kind known
  cases oddMask x <;> simp <;> split <;> simp_all

theorem pairKind (t : Bool) (x : Mask) (h : oddMask x = false) (m : x ∈ pairs (core t)) :
    kind t x = pair := by simp [kind,h,m]

def credit (_t : Bool) (u : K) (p : Bool) : Int :=
  (if p then (if u.odd then 3 else 6) else 0) +
    (if u == helper then 8 else 0)
def adjustment (_t : Bool) (u : K) (p : Bool) : Int :=
  (match u with
    | boundary => 6
    | helper => -12
    | pair => 0
    | other => 0) - (if p then (if u.odd then 9 else 6) else 0)
def bank (t : Bool) (A : Board) :=
  (A.map fun w => credit t (kind t w.1) (oddMask w.2)).sum

theorem bank_perm (t : Bool) {A B : Board} (p : A.Perm B) : bank t A = bank t B := by
  unfold bank
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons,Int.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem bank_cons (t : Bool) (x y : Mask) (A : Board) :
    bank t ((x,y)::A) = credit t (kind t x) (oddMask y) + bank t A := by
  simp only [bank,List.map_cons,List.sum_cons]

def value (_t : Bool) (u : K) (d n : Nat) : Int :=
  (if u.odd then 3 else 6) * n +
  (if u == helper then 8 else 0) * d

theorem bank_bundle (t : Bool) (v : Mask) (xs : Word) (Q : Board) :
    bank t (bundle v xs ++ Q) = value t (kind t v) xs.length (k xs) + bank t Q := by
  induction xs with
  | nil => simp [bundle,value,k]
  | cons a xs ih =>
    change bank t ((v,a)::(bundle v xs ++ Q)) = _
    rw [bank_cons,ih,List.length_cons,k_cons]
    generalize kind t v = u
    cases t <;> cases u <;> cases p : oddMask a <;> simp [value,credit,K.odd,bit,p] <;> omega

def counted (a : Bool) : Int := if a then 1 else 0
def hFlag (t : Bool) (v : Mask) := counted (kind t v == helper)
def hBank (t : Bool) (A : Board) := (A.map fun w => hFlag t w.1).sum
def effort (t : Bool) (g : Gate) := hFlag t g.1 + hFlag t g.2 - 3*hFlag t (val g)
def load (t : Bool) (gs : List Gate) := (gs.map (effort t)).sum

theorem load_cons (t : Bool) (g : Gate) (gs : List Gate) :
    load t (g::gs) = effort t g + load t gs := by simp [load]
theorem hBank_perm (t : Bool) {A B : Board} (p : A.Perm B) : hBank t A = hBank t B := by
  unfold hBank
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons,Int.add_left_comm]
  | trans _ _ i j => exact i.trans j
theorem hBank_cons (t : Bool) (x y : Mask) (A : Board) :
    hBank t ((x,y)::A) = hFlag t x + hBank t A := by simp [hBank]
theorem hBank_bundle (t : Bool) (v : Mask) (xs : Word) (Q : Board) :
    hBank t (bundle v xs ++ Q) = (xs.length : Int) * hFlag t v + hBank t Q := by
  induction xs with
  | nil => simp [bundle]
  | cons a xs ih =>
    change hBank t ((v,a)::(bundle v xs ++ Q)) = _
    rw [hBank_cons,ih,List.length_cons]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

def flag (t : Bool) (f : Test) (x : Mask) := counted (kind t x == boundary && f x)
def fBank (t : Bool) (f : Test) (A : Board) := (A.map fun w => flag t f w.1).sum
def excess (t : Bool) (f : Test) (g : Gate) := flag t f g.1 + flag t f g.2 - 2*flag t f (val g)
def press (t : Bool) (f : Test) (gs : List Gate) := (gs.map (excess t f)).sum

theorem press_cons (t : Bool) (f : Test) (g : Gate) (gs : List Gate) :
    press t f (g::gs) = excess t f g + press t f gs := by simp [press]
theorem fBank_perm (t : Bool) (f : Test) {A B : Board} (p : A.Perm B) : fBank t f A = fBank t f B := by
  unfold fBank
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons,Int.add_left_comm]
  | trans _ _ i j => exact i.trans j
theorem fBank_cons (t : Bool) (f : Test) (x y : Mask) (A : Board) :
    fBank t f ((x,y)::A) = flag t f x + fBank t f A := by simp [fBank]
theorem fBank_bundle (t : Bool) (f : Test) (v : Mask) (xs : Word) (Q : Board) :
    fBank t f (bundle v xs ++ Q) = (xs.length : Int) * flag t f v + fBank t f Q := by
  induction xs with
  | nil => simp [bundle]
  | cons a xs ih =>
    change fBank t f ((v,a)::(bundle v xs ++ Q)) = _
    rw [fBank_cons,ih,List.length_cons]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem margin (t : Bool) (v r : Mask) (xs : Word) (_n : 0 < xs.length)
    (p : bit r = k xs % 2) (b : kind t v = boundary → 0 < k xs) :
    0 ≤ 2*fcount xs.length (k xs) - ((xs.length : Int)*hFlag t v - 3*hFlag t v) ∧
    ∀ f : Test, 2*(2*fcount xs.length (k xs) - ((xs.length : Int)*hFlag t v - 3*hFlag t v)) +
       6*((xs.length : Int)*flag t f v - 2*flag t f v) ≤
       gain v xs.length (k xs) - value t (kind t v) xs.length (k xs) - adjustment t (kind t v) (oddMask r) := by
  have l := k_le xs
  unfold hFlag flag gain;rw [← kindOdd t v]
  unfold bit at p
  generalize k xs = j at *
  generalize xs.length = d at *
  generalize kind t v = u at *
  constructor
  · cases u <;> simp [counted,fcount] <;> omega
  intro f
  cases u <;> cases e : oddMask r <;> cases f v <;>
    simp [value,adjustment,K.odd,e,counted,fcount] at * <;> omega

theorem lowerGain (t : Bool) (v r : Mask) (xs : Word) (_n : 0 < xs.length)
    (p : bit r = k xs % 2)
    (b : kind t v = boundary → 0 < k xs) :
    value t (kind t v) xs.length (k xs) + adjustment t (kind t v) (oddMask r) ≤
      gain v xs.length (k xs) ∧
    (value t (kind t v) xs.length (k xs) + adjustment t (kind t v) (oddMask r) =
      gain v xs.length (k xs) →
     gain v xs.length (k xs) = 12*((k xs : Int)/2) + 10*fcount xs.length (k xs) ∧
     2*fcount xs.length (k xs) = (xs.length : Int)*hFlag t v - 3*hFlag t v) := by
  have l := k_le xs
  unfold hFlag gain;rw [← kindOdd t v]
  unfold bit at p
  generalize k xs = j at *
  generalize xs.length = d at *
  generalize kind t v = u at *
  cases t <;> cases u <;> cases e : oddMask r <;>
    simp [value,adjustment,K.odd,e,counted,fcount] at * <;> omega

def edge (a b c : K) :=
  (a == boundary && b == boundary) || (a == boundary && c == boundary) ||
  (b == boundary && c == boundary)
def bb (t : Bool) (g : Gate) :=
  edge (kind t g.1) (kind t g.2) (kind t (val g))
def token (t : Bool) (g : Gate) := kind t (val g) == pair
def hit (t : Bool) (g : Gate) := kind t (val g) == boundary


def due (t : Bool) (g : Gate) :=
  26 * counted (hit t g) + 8 * (counted (token t g) - counted (bb t g)) +
  (8 * counted (kind t (val g) == other) + 8 * (charge (core t) oddMask g : Int))

def coeff (a b : Bool) (p : Bool) : Int :=
  if a then (if b then 12 else 0) else if b then 0 else if p then 10 else 4

def feeK (a b : K) : Nat := if a = boundary ∨ b = boundary then 0 else 1
def testK (a b c : K) :=
  if a.odd then (if b.odd then feeK a b else feeK a c) else if b.odd then feeK b c else 0

theorem testK_eq (t : Bool) (g : Gate) :
    testK (kind t g.1) (kind t g.2) (kind t (val g)) = charge (core t) oddMask g := by
  simp only [testK,kindOdd,charge,feeK,fee,kindB]

private theorem localSum (t : Bool) (a b c : K) (p : Bool)
    (par : c.odd = (a.odd ^^ b.odd)) :
    26 * counted (c == boundary) + 8 * (counted (c == pair) - counted (edge a b c)) +
    (8 * counted (c == other) + 8 * (testK a b c : Int)) + coeff a.odd b.odd p ≤
    adjustment t c p + 12 + credit t a p + credit t b p := by
  revert par
  cases t <;> cases a <;> cases b <;> cases c <;> cases p <;> decide

theorem gateSum (t : Bool) (g : Gate) (p : Bool) :
    due t g + wt g p ≤ adjustment t (kind t (val g)) p + 12 +
      credit t (kind t g.1) p + credit t (kind t g.2) p := by
  have s := localSum t (kind t g.1) (kind t g.2) (kind t (val g)) p
    (by rw [kindOdd,kindOdd,kindOdd];exact odd_additive _ _)
  rw [kindOdd,kindOdd,testK_eq] at s
  exact s

theorem effort_eq (t : Bool) (g : Gate) :
    8 * effort t g = due t g + 6 * counted (hit t g) + 16 * ee g + 24 * oo g - 24 := by
  have h : (kind t (val g)).odd = ((kind t g.1).odd ^^ (kind t g.2).odd) := by
    rw [kindOdd,kindOdd,kindOdd];exact odd_additive _ _
  simp only [effort,hFlag,due,hit,token,bb,ee,oo,← kindOdd t,← testK_eq]
  generalize kind t (val g) = c at *
  generalize kind t g.1 = a at *
  generalize kind t g.2 = b at *
  revert h
  cases a <;> cases b <;> cases c <;> decide
end MC.Reverse
