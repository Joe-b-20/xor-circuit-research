import XorCert.Sound

/-!
# Completeness of the checker

`check_complete`: if a circuit is `Certified` for a matrix whose rows have no bits at or beyond
column `n` (every row `< 2^n`), the checker accepts.  So the checker rejects only circuits that
are wrong, or claims that are wrong.
-/

namespace XorCert

theorem dot_false (r k : Nat) : dot r k (fun _ => false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dot, ih]

theorem dot_unit (r k j : Nat) : dot r k (fun i => decide (i = j)) = (decide (j < k) && r.testBit j) := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot, ih]
    by_cases h : j < k
    · have h1 : k ≠ j := by omega
      have h2 : j < k + 1 := by omega
      simp [h, h1, h2]
    · by_cases h' : j = k
      · subst h'; simp
      · have h1 : k ≠ j := fun e => h' e.symm
        have h2 : ¬ j < k + 1 := by omega
        simp [h, h1, h2]

/-- Masks are determined by their values: a mask below `2^(n+1)` whose value is the map of the row
`r < 2^n` with constant `c` is `r` with bit `n` set to `c`. -/
theorem mask_eq (n M r : Nat) (c : Bool) (hM : M < 2 ^ (n + 1)) (hr : r < 2 ^ n)
    (h : ∀ x, maskVal n x (M, 0) = (dot r n x ^^ c)) :
    M = r ^^^ (bif c then 2 ^ n else 0) := by
  have h0 := h (fun _ => false)
  simp only [maskVal, dot_false, Bool.false_xor] at h0
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hj : j < n
  · have hj' := h (fun i => decide (i = j))
    simp only [maskVal, dot_unit, hj, decide_true, Bool.true_and] at hj'
    rw [h0] at hj'
    have hc : (bif c then 2 ^ n else 0).testBit j = false := by
      cases c <;> simp [Nat.testBit_two_pow, Nat.zero_testBit]; omega
    rw [hc, Bool.xor_false]
    generalize M.testBit j = a at hj'
    generalize r.testBit j = b at hj'
    cases a <;> cases b <;> cases c <;> simp_all
  · by_cases hjn : j = n
    · subst hjn
      rw [h0, Nat.testBit_lt_two_pow hr]
      cases c <;> simp [Nat.zero_testBit]
    · have h1 : n + 1 ≤ j := by omega
      have hMj : M.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hM (Nat.pow_le_pow_right (by omega) h1))
      have hrj : r.testBit j = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))
      have hcj : (bif c then 2 ^ n else 0).testBit j = false := by
        cases c <;> simp [Nat.testBit_two_pow, Nat.zero_testBit]; omega
      rw [hMj, hrj, hcj]; rfl

theorem zero_row (n r : Nat) (c : Bool) (hr : r < 2 ^ n) (h : ∀ x, false = (dot r n x ^^ c)) :
    r = 0 ∧ c = false := by
  have h0 := h (fun _ => false)
  simp only [dot_false, Bool.false_xor] at h0
  refine ⟨?_, h0.symm⟩
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.zero_testBit]
  by_cases hj : j < n
  · have := h (fun i => decide (i = j))
    simp only [dot_unit, hj, decide_true, Bool.true_and, ← h0, Bool.xor_false] at this
    exact this.symm
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hr (Nat.pow_le_pow_right (by omega) (by omega)))

/-- The gate pass succeeds on a well-formed gate list, and keeps masks below `2^(n+1)`. -/
theorem run_complete (n : Nat) (xn : List Nat) :
    ∀ (gs L : List (Nat × Nat)) (k : Nat),
    (∀ p ∈ L, p.1 < 2 ^ (n + 1)) →
    (∀ i (h : i < gs.length), gs[i].1 < L.length + i ∧ gs[i].2 < L.length + i) →
    ∃ L' : List (Nat × Nat), run (2 ^ n) xn gs L.reverse L.length k = some L'.reverse ∧ ∀ p ∈ L', p.1 < 2 ^ (n + 1) := by
  intro gs
  induction gs with
  | nil => intro L k hL _; exact ⟨L, by simp [run], hL⟩
  | cons g gs ih =>
    intro L k hL hwf
    obtain ⟨a, b⟩ := g
    have h0 := hwf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    have hab : (Nat.blt a L.length && Nat.blt b L.length) = true := by
      simp [Nat.blt_eq, h0.1, h0.2]
    have hbound : ∀ p ∈ L ++ [combine (2 ^ n) (memB k xn) (L.getD a (0, 0)) (L.getD b (0, 0))],
        p.1 < 2 ^ (n + 1) := by
      have hget : ∀ i, (L.getD i (0, 0)).1 < 2 ^ (n + 1) := by
        intro i
        rw [List.getD_eq_getElem?_getD]
        cases hi : L[i]? with
        | none => simp; exact Nat.two_pow_pos _
        | some p => simp; exact hL p (List.mem_of_getElem? hi)
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | hp
      · exact hL p hp
      · subst hp
        simp only [combine]
        have hc : (bif memB k xn then 2 ^ n else 0) < 2 ^ (n + 1) := by
          cases memB k xn
          · exact Nat.two_pow_pos _
          · exact Nat.pow_lt_pow_right (by omega) (by omega)
        exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (hget a) (hget b)) hc
    have hwf' : ∀ i (h : i < gs.length), gs[i].1 < (L ++ [combine (2 ^ n) (memB k xn)
        (L.getD a (0, 0)) (L.getD b (0, 0))]).length + i ∧ gs[i].2 < (L ++ [combine (2 ^ n)
        (memB k xn) (L.getD a (0, 0)) (L.getD b (0, 0))]).length + i := by
      intro i hi
      have := hwf (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      simp; omega
    obtain ⟨L', hrun, hL'⟩ := ih _ (k + 1) hbound hwf'
    refine ⟨L', ?_, hL'⟩
    simp only [run, hab, Bool.cond_true]
    rw [getR_reverse L a h0.1, getR_reverse L b h0.2]
    have hrev : ∀ p, p :: L.reverse = (L ++ [p]).reverse := by simp
    rw [hrev, show L.length + 1 = (L ++ [combine (2 ^ n) (memB k xn) (L.getD a (0, 0))
      (L.getD b (0, 0))]).length by simp]
    exact hrun

/-- Value of an output read from the table. -/
def outVal (n : Nat) (x : Nat → Bool) (L : List (Nat × Nat)) : Option Nat → Bool
  | some i => (L.map (maskVal n x)).getD i false
  | none => false

/-- The output pass succeeds when every output computes its row. -/
theorem outs_complete (n : Nat) (L : List (Nat × Nat)) (hL : ∀ p ∈ L, p.1 < 2 ^ (n + 1)) :
    ∀ (os : List (Option Nat)) (rs : List Nat) (cs : List Bool),
    (∀ o ∈ os, ∀ i, o = some i → i < L.length) →
    (∀ r ∈ rs, r < 2 ^ n) →
    (∀ x, os.map (outVal n x L) = applyRows n x rs cs) →
    (outs (2 ^ n) L.reverse L.length os rs cs).isSome := by
  intro os
  induction os with
  | nil =>
    intro rs cs _ _ h
    cases rs with
    | nil => simp [outs]
    | cons r rs => have := h (fun _ => false); simp [applyRows] at this
  | cons o os ih =>
    intro rs cs hos hrs h
    cases rs with
    | nil => have := h (fun _ => false); simp [applyRows] at this
    | cons r rs =>
      have hx : ∀ x, outVal n x L o = (dot r n x ^^ cs.headD false) ∧
          os.map (outVal n x L) = applyRows n x rs cs.tail := by
        intro x; have := h x; simp only [List.map_cons, applyRows, List.cons.injEq] at this
        exact this
      have hrest := ih rs cs.tail (fun o' ho' => hos o' (List.mem_cons_of_mem _ ho'))
        (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (fun x => (hx x).2)
      simp only [outs]
      cases hd : outs (2 ^ n) L.reverse L.length os rs cs.tail with
      | none => rw [hd] at hrest; simp at hrest
      | some d =>
        simp only
        have hr : r < 2 ^ n := hrs r (by simp)
        cases o with
        | none =>
          obtain ⟨h1, h2⟩ := zero_row n r (cs.headD false) hr (fun x => by simpa [outVal] using (hx x).1)
          subst h1
          simp only [outOne]
          rw [h2]
          simp
        | some i =>
          have hi : i < L.length := hos (some i) (by simp) i rfl
          have hm := mask_eq n (L.getD i (0, 0)).1 r (cs.headD false) ?_ hr ?_
          · simp only [outOne, getR_reverse L i hi, hm]
            simp
            exact ⟨hi, hr⟩
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            exact hL _ (List.getElem_mem hi)
          · intro x
            have := (hx x).1
            simp only [outVal] at this
            have e1 := getD_map' (maskVal n x) L (0, 0) i
            rw [maskVal_zero] at e1
            rw [e1] at this
            rw [← this]
            simp [maskVal]

/-- **Completeness.** A certified circuit passes the checker, provided the matrix rows have no
bits at or beyond column `n`. -/
theorem check_complete (c : Circuit) (m : Matrix) (G D : Nat)
    (hrows : ∀ r ∈ m.rows, r < 2 ^ m.n) (h : Certified c m G D) : check c m G D = true := by
  obtain ⟨⟨hn, ⟨hwf, hout⟩, hev⟩, hG, hD⟩ := h
  rw [← hn] at hrows
  unfold check
  rw [inputTable_eq]
  generalize hL0 : (List.range c.n).map (fun j => ((2 ^ j : Nat), (0 : Nat))) = L0
  have hL0len : L0.length = c.n := by rw [← hL0]; simp
  have hL0b : ∀ p ∈ L0, p.1 < 2 ^ (c.n + 1) := by
    intro p hp; rw [← hL0] at hp
    simp only [List.mem_map, List.mem_range] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  obtain ⟨L', hrun, hL'⟩ := run_complete c.n c.xnor c.gates L0 0 hL0b
    (by rw [hL0len]; exact hwf)
  obtain ⟨-, L'', hacc, hlen, -, hd3⟩ := run_sound c.n (fun _ => false) c.xnor c.gates L0 0 _ hrun
  have hLL : L'' = L' := (List.reverse_inj.mp hacc).symm
  subst hLL
  rw [hL0len] at hrun
  have hlen' : c.n + c.gates.length = L''.length := by rw [hlen, hL0len]
  have hvals : ∀ x, L''.map (maskVal c.n x) = c.signals x := by
    intro x
    obtain ⟨-, L3, hacc3, _, hv, -⟩ := run_sound c.n x c.xnor c.gates L0 0 _
      (by rw [hL0len]; exact hrun)
    have : L3 = L'' := (List.reverse_inj.mp hacc3).symm
    subst this
    rw [hv, ← hL0, inputs_values]; rfl
  have hdeps : L''.map Prod.snd = c.depths := by
    rw [hd3, ← hL0, inputs_depths]; rfl
  have hsome := outs_complete c.n L'' hL' c.outputs m.rows m.consts
    (by intro o ho i hi; rw [← hlen']; exact hout o ho i hi) hrows
    (by
      intro x
      have := hev x
      simp only [Circuit.eval, Matrix.apply, ← hn] at this
      rw [← this]
      apply List.map_congr_left
      intro o _
      cases o <;> simp [Circuit.outValue, outVal, hvals x])
  have e1 : Nat.beq c.n m.n = true := by rw [hn]; exact Nat.beq_refl _
  have e2 : Nat.beq c.gates.length G = true := by rw [← hG]; exact Nat.beq_refl _
  rw [e1, e2, hrun, hlen']
  simp only [Bool.true_and]
  cases hd : outs (2 ^ c.n) L''.reverse L''.length c.outputs m.rows m.consts with
  | none => rw [hd] at hsome; simp at hsome
  | some d =>
    simp only
    obtain ⟨-, -, h3⟩ := outs_sound c.n (fun _ => false) L'' c.outputs m.rows m.consts d hd
    have hdD : d = D := by
      rw [h3, hdeps, ← hD]
      simp only [Circuit.depth]
      congr 1
    rw [hdD]
    exact Nat.beq_refl _

end XorCert
