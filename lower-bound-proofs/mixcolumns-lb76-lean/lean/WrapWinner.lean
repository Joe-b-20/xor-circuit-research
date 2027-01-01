import WrapCheck

namespace MC.Cut.Strip.Fold.Triad.Wrap

def helpers : List Val := [48,96,112,176,224]

/-- Operand masks in execution order for stripes 7 and 0. -/
def gates : List (Val × Val) :=
  [(1,2),(2,4),(4,8),(1,8),(2,12),(1,12),(8,3),(1,6),
   (16,32),(32,64),(16,96),(128,48),(128,96),
   (3,224),(3,48),(6,96),(176,102),(12,176),(112,188),(9,112),(224,121)]

private def check (A : List Val) : List (Val × Val) → Bool
  | [] => targets.all A.contains
  | (x,y) :: gs =>
    A.contains x && A.contains y &&
    (targets ++ helpers).contains (x ^^^ y) && check ((x ^^^ y) :: A) gs

private theorem sound (A : List Val) (gs : List (Val × Val))
    (r : ∀ t ∈ A, Reach helpers t) (v : check A gs = true) :
    ∀ t ∈ targets, Reach helpers t := by
  induction gs generalizing A with
  | nil =>
    exact fun t m => r t (List.contains_iff_mem.mp (List.all_eq_true.mp v t m))
  | cons g gs ih =>
    rcases g with ⟨x,y⟩
    simp only [check,Bool.and_eq_true,List.contains_iff_mem,List.mem_append] at v
    obtain ⟨⟨⟨u,w⟩,a⟩,s⟩ := v
    refine ih _ ?_ s
    intro t m
    rcases List.mem_cons.mp m with rfl|n
    · exact .step (r x u) (r y w) a
    exact r t n

theorem upper : gates.length = 21 ∧ helpers.length = 5 ∧ ∀ t ∈ targets, Reach helpers t :=
  ⟨rfl,rfl,sound base gates (fun _ m => .base m) (by native_decide)⟩

theorem exactHelpers : ∀ n : Nat, (∃ H : List Val, H.length ≤ n ∧ ∀ t ∈ targets, Reach H t) ↔
    5 ≤ n := by
  intro n
  constructor
  · rintro ⟨H,d,w⟩
    exact Nat.le_trans (lower H w) d
  exact fun d => ⟨helpers,d,upper.2.2⟩

end MC.Cut.Strip.Fold.Triad.Wrap
