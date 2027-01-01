import Std

/-!
Five extra even coordinates. Bit i of a natural number indicates the
presence of slot i in one relation. The two orientations have different
tests. This file verifies the finite implications of those tests.
-/
namespace MC.Slots
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
abbrev Masks := List Nat
def positions := List.range 5
def bits (w : Nat) := positions.filter (fun i => w.testBit i)
def size (w : Nat) := (bits w).length
def domain (lo : Nat) := (List.range 32).filter fun w =>
  decide (lo ≤ size w ∧ size w ≤ 3)

/-- Keep every sublist that passes the local tests on insertion. -/
def collect (test : Nat → Masks → Bool) : Masks → List Masks
 | [] => [[]]
 | x::xs =>
    let tail := collect test xs
    tail ++ ((tail.filter (test x)).map (x :: ·))

def Built (test : Nat → Masks → Bool) : Masks → Prop
 | [] => True
 | x::xs => test x xs = true ∧ Built test xs

theorem complete {test : Nat → Masks → Bool} {xs pool : Masks}
    (sub : xs.Sublist pool) (fit : Built test xs) :
    xs ∈ collect test pool := by
  induction sub with
  | slnil => simp [collect]
  | cons x s ih =>
    rw [collect]; exact List.mem_append.mpr (.inl (ih fit))
  | cons₂ x s ih =>
    rw [Built] at fit
    rw [collect]
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,
      List.mem_filter.mpr ⟨ih fit.2,fit.1⟩,rfl⟩))

/- Transposed orientation. Check every combination that contains the
new row, truncating a branch when it already has budget at least 12. -/
def cost (w : Nat) := 6 - 2 * size w
def safe (v n : Nat) : Masks → Bool
 | [] => decide (v ≠ 0 ∨ 12 ≤ n)
 | x::xs =>
   decide (12 ≤ n) || (safe v n xs && safe (v ^^^ x) (n + cost x) xs)
def addT (x : Nat) (xs : Masks) := safe x (cost x) xs

theorem safe_sum {xs ys : Masks} (sub : ys.Sublist xs)
    {v n : Nat} (ok : safe v n xs = true)
    (zero : ys.foldl (· ^^^ ·) v = 0) : 12 ≤ n + (ys.map cost).sum := by
  induction sub generalizing v n with
  | slnil => simp at zero; simpa [safe,zero] using ok
  | cons x s ih =>
    simp only [safe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h | h
    · omega
    · exact ih h.1 zero
  | cons₂ x s ih =>
    simp only [safe,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at ok
    rcases ok with h | h
    · omega
    · have z := ih h.2 zero
      simpa [Nat.add_assoc] using z

theorem safe_of_sums {xs : Masks} {v n : Nat}
    (ok : ∀ ys : Masks, ys.Sublist xs → ys.foldl (· ^^^ ·) v = 0 →
      12 ≤ n + (ys.map cost).sum) : safe v n xs = true := by
  induction xs generalizing v n with
  | nil =>
    rw [safe,decide_eq_true_eq]
    by_cases z : v = 0
    · exact .inr (by simpa using ok [] .slnil z)
    · exact .inl z
  | cons x xs ih =>
    rw [safe,Bool.or_eq_true,Bool.and_eq_true]
    right
    refine ⟨ih (fun ys sy eq => ok ys (.cons _ sy) eq),ih ?_⟩
    intro ys sy eq
    simpa [Nat.add_assoc] using ok (x::ys) (.cons₂ _ sy) eq

def Long (xs : Masks) := ∀ ys : Masks, ys.Sublist xs → ys ≠ [] →
  ys.foldl (· ^^^ ·) 0 = 0 → 12 ≤ (ys.map cost).sum

theorem long_built {xs : Masks} (l : Long xs) : Built addT xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [Built]
    refine ⟨safe_of_sums ?_,ih (fun ys sy => l ys (.cons _ sy))⟩
    intro ys sy eq
    have h := l (x::ys) (.cons₂ x sy) (by simp)
    simpa using h (by simpa using eq)

/-- The possible lists are exactly the four other singletons and the
four pairs joining them to one fixed center. -/
def star (i : Nat) := (domain 1).filter fun x =>
  (decide (size x = 1) && !x.testBit i) || (decide (size x = 2) && x.testBit i)
def transposeTest := (collect addT (domain 1)).all fun xs =>
  decide (xs.length < 8) || positions.any (fun i => xs == star i)
theorem checkT : transposeTest = true := by native_decide

theorem forced_star {xs : Masks} (sub : xs.Sublist (domain 1))
    (l : Long xs) (large : 8 ≤ xs.length) :
    ∃ i ∈ positions, xs = star i := by
  have h := List.all_eq_true.mp checkT xs (complete sub (long_built l))
  simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,beq_iff_eq] at h
  exact h.resolve_left (by omega)

#print axioms MC.Slots.forced_star
end MC.Slots
