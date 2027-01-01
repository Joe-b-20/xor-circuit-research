import TwoAxisTable

namespace MC.Side.TwoAxisTable
open OneHeight (N low)
set_option maxHeartbeats 3000000

/-- If the opposite label determines one of two nonzero pairs, three
    distinct active lows in one gate force all its opposite lows to vanish. -/
theorem triangle {a b u v x y z i j k : N}
    (d : u ≠ v) (nz : x ≠ 0) (ny : y ≠ 0) (nn : z ≠ 0)
    (ix : i ≠ 0 → (x = a ∧ i = u) ∨ (x = b ∧ i = v))
    (jy : j ≠ 0 → (y = a ∧ j = u) ∨ (y = b ∧ j = v))
    (kz : k ≠ 0 → (z = a ∧ k = u) ∨ (z = b ∧ k = v))
    (f : x = y ^^^ z) (g : i = j ^^^ k) : i = 0 ∧ j = 0 ∧ k = 0 := by
  bv_decide

/-- An active low is inherited from one parent whenever the opposite
    coordinate appears in the gate. -/
theorem inheritance {a b u v x y z i j k : N} {A : List Val}
    (nz : x ≠ 0) (d : i ≠ 0 ∨ j ≠ 0) (f : x = y ^^^ z) (g : i = j ^^^ k)
    (jy : y ≠ 0 → j ≠ 0 → (y = a ∧ j = u) ∨ (y = b ∧ j = v))
    (kz : z ≠ 0 → k ≠ 0 → (z = a ∧ k = u) ∨ (z = b ∧ k = v))
    (tri : y ≠ 0 → z ≠ 0 → i = 0 ∧ j = 0 ∧ k = 0)
    (l : y ≠ 0 → ∃ t ∈ A, low t = y)
    (r : z ≠ 0 → ∃ t ∈ A, low t = z) :
    (∃ t ∈ A, low t = x) ∧ (i = 0 → x = a ∨ x = b) := by
  have alt : x = y ∨ x = z := by bv_decide
  rcases alt with e|e
  · obtain ⟨y,m,t⟩ := l (by bv_decide)
    refine ⟨⟨y,m,t.trans e.symm⟩,fun z => ?_⟩
    have j := jy (by bv_decide) (by bv_decide)
    bv_decide
  obtain ⟨y,m,t⟩ := r (by bv_decide)
  refine ⟨⟨y,m,t.trans e.symm⟩,fun z => ?_⟩
  have j := kz (by bv_decide) (by bv_decide)
  bv_decide

/-- A closed set containing the inputs but missing a target. It is closed
    under ordinary XORs and height changes at either previously seen low. -/
theorem barrier (a b : N) (H : List Val) (m : H ∈ Optimal.table) :
    ∃ A : List Val, starts ⊆ A ∧ ¬targets ⊆ A ∧
      ∀ x ∈ OneHeight.alphabet H, permitted a b A x → x ∈ A := by
  let A := reached H a b
  have cert := List.all_eq_true.mp checked H m
  obtain ⟨bad,closed⟩ := Bool.and_eq_true_iff.mp (of_decide_eq_true cert a b)
  refine ⟨A,starts_sub H a b,?_,?_⟩
  · intro sub
    have yes : targets.all A.contains := List.all_eq_true.mpr
      (fun _ w => List.contains_iff_mem.mpr (sub w))
    change (!targets.all A.contains) = true at bad
    rw [yes] at bad;contradiction
  intro x w k
  have t := List.all_eq_true.mp closed _ w
  exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp t).resolve_right
    (fun h => by change (!permitted a b A x) = true at h;rw [k] at h;contradiction))

end MC.Side.TwoAxisTable
