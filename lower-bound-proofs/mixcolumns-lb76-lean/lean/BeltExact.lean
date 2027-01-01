import BeltProof

namespace MC.Belt

/-- The exhaustive check uses the compiled Lean definitions of the search. -/
theorem certificate : scan 5 known = true := by native_decide

theorem lower (H : List Val) (w : ∀ t ∈ targets, Reach H t) :
    6 ≤ H.length := lowerOfScan certificate H w

/-- Chronological gates, given by their two earlier masks. -/
def program : List (Val × Val) :=
  [(16,32),(32,64),(64,128),(128,16),
   (1,2),(1,4),(2,8),(16,3),(192,5),(96,19),
   (4,10),(8,5),(1,10),(2,5),
   (144,115),(19,197),(10,115),(197,121)]

def basis : List Val := [0,1,2,4,8,16,32,64,128]
def executes : List Val → List (Val × Val) → Prop
| A, [] => targets ⊆ A
| A, (x,y)::R => x ∈ A ∧ y ∈ A ∧ executes ((x ^^^ y)::A) R

def valid : List Val → List (Val × Val) → Bool
| A, [] => targets.all A.contains
| A, (x,y)::R => A.contains x && A.contains y && valid ((x ^^^ y)::A) R

theorem accepted {R : List (Val × Val)} {A : List Val} (v : valid A R) : executes A R := by
  induction R generalizing A with
  | nil => exact fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp v _ m)
  | cons g R ih =>
    obtain ⟨x,y⟩ := g
    simp only [valid,Bool.and_eq_true,List.contains_iff_mem] at v
    exact ⟨v.1.1,v.1.2,ih v.2⟩

def extras : List (Val × Val) → List Val
| [] => []
| (x,y)::R => if x ^^^ y ∈ targets then extras R else (x ^^^ y)::extras R

def hits : List (Val × Val) → List Val
| [] => []
| (x,y)::R => if x ^^^ y ∈ targets then (x ^^^ y)::hits R else hits R

theorem costs (R : List (Val × Val)) : (hits R).length + (extras R).length = R.length := by
  induction R with
  | nil => rfl
  | cons g R ih =>
    obtain ⟨x,y⟩ := g
    rw [hits,extras,List.length_cons];split <;> simp only [List.length_cons] <;> omega

theorem covered {A : List Val} {R : List (Val × Val)} (v : executes A R) :
    ∀ t ∈ targets, t ∈ A ∨ t ∈ hits R := by
  induction R generalizing A with
  | nil => exact fun _ m => .inl (v m)
  | cons g R ih =>
    obtain ⟨x,y⟩ := g
    intro t m
    rw [hits]
    rcases ih v.2.2 t m with a | b
    · rcases List.mem_cons.mp a with rfl | h
      · right;rw [if_pos m];exact List.mem_cons_self
      exact .inl h
    right;split
    · exact List.mem_cons_of_mem _ b
    exact b

theorem generated {A H : List Val} {R : List (Val × Val)} (v : executes A R)
    (b : ∀ x ∈ A, Reach H x) (e : extras R ⊆ H) : ∀ t ∈ targets, Reach H t := by
  induction R generalizing A with
  | nil => exact fun x m => b x (v m)
  | cons g R ih =>
    obtain ⟨x,y⟩ := g
    have u : x ^^^ y ∈ targets ∨ x ^^^ y ∈ H := by
      rw [extras] at e
      split at e
      · exact .inl (by assumption)
      exact .inr (e List.mem_cons_self)
    have tail : extras R ⊆ H := by
      rw [extras] at e
      split at e
      · exact e
      exact (List.cons_subset.mp e).2
    apply ih v.2.2 _ tail
    intro t m
    rcases List.mem_cons.mp m with rfl | a
    · exact .step (b _ v.1) (b _ v.2.1) u
    exact b _ a

private theorem subLen {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := sub _ List.mem_cons_self
    have he := ih (ys := ys.erase x) nd (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem x hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega
theorem optimum18 : program.length = 18 ∧ executes basis program ∧
    ∀ R, executes basis R → 18 ≤ R.length := by
  refine ⟨rfl,accepted (by decide +kernel),?_⟩
  intro R v
  have a := lower (extras R) (generated v (fun _ m => .base m) (List.Subset.refl _))
  have s : targets ⊆ hits R := by
    intro t m
    exact (covered v t m).resolve_left ((by decide +kernel : ∀ x ∈ targets, x ∉ basis) t m)
  have b := subLen (ys:=hits R) (by decide : targets.Nodup) (fun _ m => s m)
  rw [show targets.length = 12 from rfl] at b
  have := costs R
  omega

#print axioms optimum18
end MC.Belt
