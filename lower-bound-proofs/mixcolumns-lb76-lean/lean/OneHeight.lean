import MixedFamily

namespace MC.Side.OneHeight
set_option maxHeartbeats 0
set_option maxRecDepth 16000
abbrev N := BitVec 4

def low (x : Val) := x.extractLsb' 0 4
def alphabet (H : List Val) := [1,2,4,8] ++ targets ++ H
def starts (e : N) : List Val := [0,1,2,4,8,e ++ (0 : N)]
def permitted (a : N) (A : List Val) (x : Val) :=
  low x == a || A.any fun y => A.contains (x ^^^ y)
def search (a : N) : Nat → List Val → List Val → List Val
  | 0,_,A => A
  | n+1,L,A =>
    match L.find? (permitted a A) with
    | none => A
    | some t => search a n (L.erase t) (t::A)
def reached (H : List Val) (a e : N) :=
  search a 13 (targets ++ H) (starts e)
def blocked (H : List Val) (a e : N) :=
  let A := reached H a e
  !(targets.all A.contains) &&
    (alphabet H).all fun t => A.contains t || !permitted a A t
def good (H : List Val) :=
  (alphabet H).all (fun x => !(x.getLsbD 4 ^^ x.getLsbD 5 ^^ x.getLsbD 6 ^^ x.getLsbD 7)) &&
  decide (∀ a e : N, blocked H a e = true)

theorem checked : Optimal.table.all good = true := by native_decide

theorem starts_sub (H : List Val) (a e : N) : starts e ⊆ reached H a e := by
  suffices t : ∀ n L A, A ⊆ search a n L A from t _ _ _
  intro n
  induction n with
  | zero => intro L A; exact List.Subset.refl _
  | succ n ih =>
    intro L A
    rw [search]
    split
    · exact List.Subset.refl _
    exact fun x m => ih _ _ (List.mem_cons_of_mem _ m)
end MC.Side.OneHeight
