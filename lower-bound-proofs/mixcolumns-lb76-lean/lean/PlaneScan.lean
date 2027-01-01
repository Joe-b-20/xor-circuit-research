import SideCheck
namespace MC.Side.PlaneScan
abbrev Low := BitVec 4
def low (x : Val) := x.extractLsb' 0 4
def spans (R : List Low) := R.contains 0 && R.all fun x => R.all fun y => R.contains (x ^^^ y)

/-- The two closure obligations for a list of pure helpers. -/
def Solvable (S : List Low) (H : List Val) : Prop :=
  ∀ (R : List Low) (A : List Val), (0 : Low) ∈ R →
    (∀ x ∈ R, ∀ y ∈ R, x ^^^ y ∈ R) → base ⊆ A →
    (∀ x ∈ A, low x ∈ S → low x ∈ R) →
    (∀ x ∈ targets ++ H, low x ∈ R → x ∈ A) →
    (∀ x ∈ A, ∀ y ∈ A, x ^^^ y ∈ targets ++ H → x ^^^ y ∈ A) →
    targets ⊆ A

private def starts := Array.ofFn fun i : Fin 256 => base.contains (BitVec.ofFin i)
private def direct := Array.ofFn fun i : Fin 256 =>
  base.any fun a => base.contains (a ^^^ BitVec.ofFin i)
@[inline] def init (x : Val) := starts[x.toNat]!
@[inline] def soon (x : Val) := direct[x.toNat]!
@[inline] def can (A : List Val) (t : Val) :=
  soon t || A.any fun x => init (t ^^^ x) || A.contains (t ^^^ x)
def advance : Nat → List Val → List Val → List Val
  | 0,_,A => A
  | n+1,T,A =>
    match T.find? (can A) with
    | none => A
    | some x => advance n (T.erase x) (x :: A)

def reached (R : List Low) (L : List Val) :=
  let (A,T) := L.partition fun x => R.contains (low x) || init x
  advance T.length T A

def block (S R : List Low) (L : List Val) :=
  let A := reached R L
  !(targets.all A.contains) &&
    ((base ++ A).all fun x => !S.contains (low x) || R.contains (low x)) &&
    L.all fun x => A.contains x || (!R.contains (low x) && !can A x)

def check (S : List Low) (H : List Val) :=
  block S S (targets ++ H) || block S [0] (targets ++ H)

def pool := base ++ targets
private def inPool := Array.ofFn fun i : Fin 256 => pool.contains (BitVec.ofFin i)
@[inline] def common (x : Val) := inPool[x.toNat]!
def missing (K : List Val) (t : Val) :=
  !(K.any fun x => common (t ^^^ x) || K.contains (t ^^^ x))

def branch (S : List Low) (f : List Val → Bool) : Nat → List Val → Bool
  | 0,K => ((targets.filter fun t => !S.contains (low t)).any (missing K)) || f K
  | n+1,K =>
    match (targets.filter fun t => !S.contains (low t)).find? (missing K) with
    | none => vals.all fun x => branch S f n (x::K)
    | some t =>
      ((pool ++ K).all fun x => common (t ^^^ x) || branch S f n ((t ^^^ x)::K)) &&
      (n == 0 || vals.all fun x =>
        let y := t ^^^ x
        !(x < y) || common x || common y || branch S f (n-1) (x::y::K))

def planes := ((List.range 16).map (BitVec.ofNat 4)).flatMap fun x =>
  ((List.range 16).map (BitVec.ofNat 4)).filterMap fun y =>
    if x ≠ 0 ∧ x < y ∧ y < (x ^^^ y) then some [0,x,y,x ^^^ y] else none
end MC.Side.PlaneScan
