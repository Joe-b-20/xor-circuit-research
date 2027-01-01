import OneHeight

/- Each free height change must occur at a low label already reached.
   Two such labels still cannot complete any optimal five-helper table. -/
namespace MC.Side.TwoAxisTable
open OneHeight (N low alphabet)
set_option maxHeartbeats 0
set_option maxRecDepth 16000

def starts : List Val := [0,1,2,4,8]
def permitted (a b : N) (A : List Val) (x : Val) :=
  ((low x == a || low x == b) && A.any (fun y => low y == low x)) ||
    A.any fun y => A.contains (x ^^^ y)
def search (a b : N) : Nat → List Val → List Val → List Val
  | 0,_,A => A
  | n+1,L,A =>
    match L.find? (permitted a b A) with
    | none => A
    | some t => search a b n (L.erase t) (t::A)
def reached (H : List Val) (a b : N) := search a b 13 (targets ++ H) starts
def blocked (H : List Val) (a b : N) :=
  let A := reached H a b
  !(targets.all A.contains) &&
    (alphabet H).all fun t => A.contains t || !permitted a b A t

theorem checked : Optimal.table.all (fun H => decide (∀ a b : N, blocked H a b = true)) = true :=
  by native_decide

theorem starts_sub (H : List Val) (a b : N) : starts ⊆ reached H a b := by
  suffices t : ∀ n L A, A ⊆ search a b n L A from t _ _ _
  intro n
  induction n with
  | zero => intro L A; exact List.Subset.refl _
  | succ n ih =>
    intro L A
    rw [search]
    split
    · exact List.Subset.refl _
    exact fun x m => ih _ _ (List.mem_cons_of_mem _ m)
end MC.Side.TwoAxisTable
