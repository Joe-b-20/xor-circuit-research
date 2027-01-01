import Std

/-!
A counting proof of the projected triangle rank inequality.
No library of matrices is needed. Input coordinates encode combinations
of independent rows, so injectivity expresses full column rank.
-/
namespace MC.RankLoss

theorem fit {xs ys : List Nat} (f : Nat → Nat) (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, f x ∈ ys)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := sub _ List.mem_cons_self
    have he := ih (ys := ys.erase (f x)) nd (by
      intro y hy
      have ne : f y ≠ f x := by
        intro e
        have eq := sep y (List.mem_cons_of_mem _ hy) x List.mem_cons_self e
        exact nx (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem x hy)))
      (by
        intro a ha b hb
        exact sep _ (List.mem_cons_of_mem _ ha) _ (List.mem_cons_of_mem _ hb))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

/-- If r independent output bits must come from n coordinates and t
independent combinations of those coordinates disappear under projection,
then at most n-t bits survive. The map may project to an arbitrary type. -/
theorem projected_rank {r t n : Nat} {Q : Type}
    (observe : BitVec n → Q)
    (lift : BitVec r → BitVec n) (tri : BitVec t → BitVec n)
    (seen : ∀ a b, observe (lift a) = observe (lift b) → a = b)
    (independent : ∀ a b, tri a = tri b → a = b)
    (vanish : ∀ x y, observe (x ^^^ tri y) = observe x) :
    r + t ≤ n := by
  have pair {a b : BitVec r} {u v : BitVec t}
      (eq : lift a ^^^ tri u = lift b ^^^ tri v) : a = b ∧ u = v := by
    have e := congrArg observe eq
    rw [vanish,vanish] at e
    have h := seen _ _ e
    subst b
    exact ⟨rfl,independent _ _ ((BitVec.xor_right_inj _).mp eq)⟩
  let code := fun i : Nat =>
    (lift (BitVec.ofNat r (i / 2^t)) ^^^ tri (BitVec.ofNat t i)).toNat
  have inj : ∀ i ∈ List.range (2^r * 2^t), ∀ j ∈ List.range (2^r * 2^t),
      code i = code j → i = j := by
    intro i hi j hj e
    have di := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (List.mem_range.mp hi)
    have dj := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t)).mpr (List.mem_range.mp hj)
    obtain ⟨a,b⟩ := pair (BitVec.toNat_inj.mp e)
    have d := congrArg BitVec.toNat a
    have m := congrArg BitVec.toNat b
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt di,Nat.mod_eq_of_lt dj] at d
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at m
    calc
      i = i % 2^t + 2^t * (i / 2^t) := (Nat.mod_add_div _ _).symm
      _ = j % 2^t + 2^t * (j / 2^t) := by rw [m,d]
      _ = j := Nat.mod_add_div _ _
  have bound := fit (ys := List.range (2^n)) code List.nodup_range
    (fun _ _ => List.mem_range.mpr (BitVec.isLt _)) inj
  rw [List.length_range,List.length_range,← Nat.pow_add] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Specialize the dimension argument to the retained represented
relations and missing contacts. The h anchored and h₀ unanchored
helpers together account for every helper. J, h, q and N bound all coordinates
remaining in the compressed representation. -/
theorem triangle_budget {r u h h₀ y q z j n t : Nat} {Q : Type}
    (count : r + u + y + z = 32 + h + h₀ + q)
    (observe : BitVec (h + q + j + n) → Q)
    (lift : BitVec (r + u) → BitVec (h + q + j + n))
    (tri : BitVec t → BitVec (h + q + j + n))
    (seen : ∀ a b, observe (lift a) = observe (lift b) → a = b)
    (independent : ∀ a b, tri a = tri b → a = b)
    (vanish : ∀ x w, observe (x ^^^ tri w) = observe x) :
    32 + h₀ + t ≤ y + z + j + n := by
  have := projected_rank observe lift tri seen independent vanish
  omega

#print axioms MC.RankLoss.projected_rank
#print axioms MC.RankLoss.triangle_budget
end MC.RankLoss
