import XorCert.Spec
import XorCert.Check

/-!
# Soundness of the checker

`check_sound : check c m G D = true → Certified c m G D`.

Invariant: the checker's table, read in signal order, holds for every signal a mask whose
value `dot mask n x ^^ mask.testBit n` is the signal's value on `x`, and the signal's depth.
-/

namespace XorCert

/-! ## The inner product -/

theorem dot_zero_row (k : Nat) (x : Nat → Bool) : dot 0 k x = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dot, ih, Nat.zero_testBit]

theorem dot_xor (a b k : Nat) (x : Nat → Bool) :
    dot (a ^^^ b) k x = (dot a k x ^^ dot b k x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [dot, ih, Nat.testBit_xor]
    generalize dot a k x = p
    generalize dot b k x = q
    generalize a.testBit k = s
    generalize b.testBit k = t
    generalize x k = u
    cases p <;> cases q <;> cases s <;> cases t <;> cases u <;> rfl

theorem dot_two_pow (j k : Nat) (x : Nat → Bool) :
    dot (2 ^ j) k x = (decide (j < k) && x j) := by
  induction k with
  | zero => simp [dot]
  | succ k ih =>
    simp only [dot, ih, Nat.testBit_two_pow]
    by_cases hjk : j < k
    · have h1 : j ≠ k := by omega
      have h2 : j < k + 1 := by omega
      simp [hjk, h1, h2]
    · by_cases hjk' : j = k
      · subst hjk'
        simp
      · have h2 : ¬ j < k + 1 := by omega
        simp [hjk, hjk', h2]

/-- Value of a mask on `x`: the inputs it selects, XOR its constant bit `n`. -/
def maskVal (n : Nat) (x : Nat → Bool) (p : Nat × Nat) : Bool :=
  dot p.1 n x ^^ p.1.testBit n

theorem maskVal_zero (n : Nat) (x : Nat → Bool) : maskVal n x (0, 0) = false := by
  simp [maskVal, dot_zero_row, Nat.zero_testBit]

theorem constBit_val (n : Nat) (x : Nat → Bool) (neg : Bool) :
    dot (bif neg then 2 ^ n else 0) n x = false ∧
    (bif neg then 2 ^ n else 0).testBit n = neg := by
  cases neg <;> simp [dot_zero_row, dot_two_pow, Nat.zero_testBit]

theorem maskVal_combine (n : Nat) (x : Nat → Bool) (neg : Bool) (p q : Nat × Nat) :
    maskVal n x (combine (2 ^ n) neg p q) = ((maskVal n x p ^^ maskVal n x q) ^^ neg) := by
  obtain ⟨h1, h2⟩ := constBit_val n x neg
  simp only [maskVal, combine, dot_xor, Nat.testBit_xor, h1, h2]
  generalize dot p.1 n x = a
  generalize dot q.1 n x = b
  generalize p.1.testBit n = s
  generalize q.1.testBit n = t
  cases a <;> cases b <;> cases s <;> cases t <;> cases neg <;> rfl

theorem memB_iff (k : Nat) (l : List Nat) : memB k l = decide (k ∈ l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [memB, ih, List.mem_cons]
    by_cases h : a = k
    · subst h; simp
    · have : Nat.beq a k = false := by
        cases hb : Nat.beq a k
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h
      rw [this]
      have h' : ¬ k = a := fun e => h e.symm
      simp [h']

/-! ## List lemmas -/

theorem getR_eq (l : List (Nat × Nat)) (i : Nat) : getR l i = l.getD i (0, 0) := by
  induction l generalizing i with
  | nil => simp [getR]
  | cons p l ih =>
    cases i with
    | zero => simp [getR]
    | succ i => simp [getR, ih]

theorem getD_map' {α β : Type} (f : α → β) (l : List α) (d : α) (i : Nat) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i => simp

/-- Reading the reversed table at `len - 1 - a` is reading the forward table at `a`. -/
theorem getR_reverse (L : List (Nat × Nat)) (a : Nat) (h : a < L.length) :
    getR L.reverse (L.length - 1 - a) = L.getD a (0, 0) := by
  rw [getR_eq]
  have h1 : L.length - 1 - a < L.reverse.length := by simp; omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h, Option.getD_some, List.getElem_reverse]
  congr 1
  omega

/-! ## Gates -/

theorem run_sound (n : Nat) (x : Nat → Bool) (xn : List Nat) :
    ∀ (gs L : List (Nat × Nat)) (k : Nat) (acc : List (Nat × Nat)),
    run (2 ^ n) xn gs L.reverse L.length k = some acc →
    (∀ i (h : i < gs.length), gs[i].1 < L.length + i ∧ gs[i].2 < L.length + i) ∧
    ∃ L' : List (Nat × Nat), acc = L'.reverse ∧ L'.length = L.length + gs.length ∧
      L'.map (maskVal n x) = runGates xn k gs (L.map (maskVal n x)) ∧
      L'.map Prod.snd = gs.foldl depthStep (L.map Prod.snd) := by
  intro gs
  induction gs with
  | nil =>
    intro L k acc h
    simp only [run, Option.some.injEq] at h
    subst h
    refine ⟨fun i hi => absurd hi (by simp), L, rfl, by simp, by simp [runGates], by simp⟩
  | cons g gs ih =>
    intro L k acc h
    obtain ⟨a, b⟩ := g
    simp only [run] at h
    cases hab : (Nat.blt a L.length && Nat.blt b L.length) with
    | false => rw [hab] at h; simp at h
    | true =>
      rw [hab] at h
      simp only [Bool.cond_true] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at hab
      obtain ⟨ha, hb⟩ := hab
      rw [getR_reverse L a ha, getR_reverse L b hb] at h
      generalize hp : combine (2 ^ n) (memB k xn) (L.getD a (0, 0)) (L.getD b (0, 0)) = p at h
      have hrev : p :: L.reverse = (L ++ [p]).reverse := by simp
      have hlen : L.length + 1 = (L ++ [p]).length := by simp
      rw [hrev, hlen] at h
      obtain ⟨hwf, L', hacc, hL'len, hv, hd⟩ := ih (L ++ [p]) (k + 1) acc h
      refine ⟨?_, L', hacc, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero => simp; omega
        | succ i =>
          have := hwf i (by simpa using hi)
          simp only [List.length_append, List.length_singleton] at this
          simp only [List.getElem_cons_succ]
          omega
      · simp [hL'len]; omega
      · rw [hv]
        simp only [runGates]
        congr 1
        simp only [List.map_append, List.map_cons, List.map_nil]
        congr 2
        have e1 := getD_map' (maskVal n x) L (0, 0) a
        have e2 := getD_map' (maskVal n x) L (0, 0) b
        rw [maskVal_zero] at e1 e2
        rw [gateValue, e1, e2, ← hp, maskVal_combine, memB_iff]
      · rw [hd, List.foldl_cons]
        congr 1
        simp only [depthStep, List.map_append, List.map_cons, List.map_nil]
        congr 2
        have e1 := getD_map' Prod.snd L (0, 0) a
        have e2 := getD_map' Prod.snd L (0, 0) b
        simp only at e1 e2
        rw [e1, e2, ← hp, combine]

/-! ## Inputs -/

theorem inputTable_eq (n : Nat) :
    inputTable n = ((List.range n).map fun j => ((2 ^ j : Nat), (0 : Nat))).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => simp [inputTable, ih, List.range_succ]

theorem inputs_values (n : Nat) (x : Nat → Bool) :
    ((List.range n).map fun j => ((2 ^ j : Nat), (0 : Nat))).map (maskVal n x)
      = (List.range n).map x := by
  rw [List.map_map]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  have : j ≠ n := by omega
  simp [maskVal, dot_two_pow, hj, this]

theorem inputs_depths (n : Nat) :
    ((List.range n).map fun j => ((2 ^ j : Nat), (0 : Nat))).map Prod.snd = List.replicate n 0 := by
  rw [List.map_map]
  apply List.ext_getElem <;> simp

/-! ## Outputs -/

theorem outs_sound (n : Nat) (x : Nat → Bool) (L : List (Nat × Nat)) :
    ∀ (os : List (Option Nat)) (rs : List Nat) (cs : List Bool) (d : Nat),
    outs (2 ^ n) L.reverse L.length os rs cs = some d →
    (∀ o ∈ os, ∀ i, o = some i → i < L.length) ∧
    os.map (fun o => match o with
      | some i => (L.map (maskVal n x)).getD i false
      | none => false) = applyRows n x rs cs ∧
    d = (os.map (fun o => match o with
      | some i => (L.map Prod.snd).getD i 0
      | none => 0)).foldr max 0 := by
  intro os
  induction os with
  | nil =>
    intro rs cs d h
    cases rs with
    | nil => simp [outs] at h; subst h; simp [applyRows]
    | cons r rs => simp [outs] at h
  | cons o os ih =>
    intro rs cs d h
    cases rs with
    | nil => simp [outs] at h
    | cons r rs =>
      simp only [outs] at h
      cases hrest : outs (2 ^ n) L.reverse L.length os rs cs.tail with
      | none => rw [hrest] at h; simp at h
      | some d' =>
        rw [hrest] at h
        simp only at h
        obtain ⟨hr1, hr2, hr3⟩ := ih rs cs.tail d' hrest
        cases o with
        | none =>
          simp only [outOne] at h
          cases hz : (Nat.beq r 0 && !cs.headD false) with
          | false => rw [hz] at h; simp at h
          | true =>
            rw [hz] at h
            simp only [Bool.cond_true, Option.some.injEq] at h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hz
            obtain ⟨hz, hc⟩ := hz
            have : r = 0 := Nat.eq_of_beq_eq_true hz
            subst this h
            refine ⟨?_, ?_, ?_⟩
            · intro o' ho' i hi
              simp only [List.mem_cons] at ho'
              rcases ho' with ho' | ho'
              · subst ho'; simp at hi
              · exact hr1 o' ho' i hi
            · simp only [List.map_cons, hr2, applyRows, dot_zero_row, hc]
              rfl
            · simp [hr3]
        | some i =>
          simp only [outOne] at h
          cases hi : (Nat.blt i L.length && Nat.blt r (2 ^ n) &&
              Nat.beq (getR L.reverse (L.length - 1 - i)).1
                (r ^^^ (bif cs.headD false then 2 ^ n else 0))) with
          | false => rw [hi] at h; simp at h
          | true =>
            rw [hi] at h
            simp only [Bool.cond_true, Option.some.injEq] at h
            simp only [Bool.and_eq_true, Nat.blt_eq] at hi
            obtain ⟨⟨hi', hr⟩, hm⟩ := hi
            rw [getR_reverse L i hi'] at h hm
            have hmr := Nat.eq_of_beq_eq_true hm
            refine ⟨?_, ?_, ?_⟩
            · intro o' ho' j hj
              simp only [List.mem_cons] at ho'
              rcases ho' with ho' | ho'
              · subst ho'; simp at hj; subst hj; exact hi'
              · exact hr1 o' ho' j hj
            · simp only [List.map_cons, hr2, applyRows, List.cons.injEq, and_true]
              have e1 := getD_map' (maskVal n x) L (0, 0) i
              rw [maskVal_zero] at e1
              rw [e1, maskVal, hmr, dot_xor, Nat.testBit_xor]
              obtain ⟨h1, h2⟩ := constBit_val n x (cs.headD false)
              rw [h1, h2, Nat.testBit_lt_two_pow hr]
              simp
            · simp only [List.map_cons, List.foldr_cons]
              rw [← h, ← hr3]
              have e2 := getD_map' Prod.snd L (0, 0) i
              simp only at e2
              rw [e2]

/-! ## Main theorem -/

/-- **Soundness.** If the checker accepts, the circuit computes the matrix (for every input
assignment), has exactly `G` gates, and has depth exactly `D`. -/
theorem check_sound (c : Circuit) (m : Matrix) (G D : Nat) (h : check c m G D = true) :
    Certified c m G D := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨hn, hG⟩, h⟩ := h
  have hn : c.n = m.n := Nat.eq_of_beq_eq_true hn
  have hG : c.gates.length = G := Nat.eq_of_beq_eq_true hG
  cases hrun : run (2 ^ c.n) c.xnor c.gates (inputTable c.n) c.n 0 with
  | none => rw [hrun] at h; simp at h
  | some acc =>
    rw [hrun] at h
    simp only at h
    cases hout : outs (2 ^ c.n) acc (c.n + c.gates.length) c.outputs m.rows m.consts with
    | none => rw [hout] at h; simp at h
    | some d =>
      rw [hout] at h
      simp only at h
      have hd : d = D := Nat.eq_of_beq_eq_true h
      rw [inputTable_eq] at hrun
      generalize hL0 : (List.range c.n).map (fun j => ((2 ^ j : Nat), (0 : Nat))) = L0 at hrun
      have hL0len : L0.length = c.n := by rw [← hL0]; simp
      have hrun' : run (2 ^ c.n) c.xnor c.gates L0.reverse L0.length 0 = some acc := by
        rw [hL0len]; exact hrun
      -- the gate pass, for an arbitrary x (the table does not depend on x)
      have key := fun x => run_sound c.n x c.xnor c.gates L0 0 acc hrun'
      obtain ⟨hwf, L', hacc, hlen, -, hdep⟩ := key (fun _ => false)
      have hvals : ∀ x, L'.map (maskVal c.n x) = c.signals x := by
        intro x
        obtain ⟨-, L'', hacc', _, hv, -⟩ := key x
        have : L'' = L' := by rw [hacc] at hacc'; exact (List.reverse_inj.mp hacc').symm
        subst this
        rw [hv, ← hL0, inputs_values]; rfl
      have hdeps : L'.map Prod.snd = c.depths := by
        rw [hdep, ← hL0, inputs_depths]; rfl
      have hout' : outs (2 ^ c.n) L'.reverse L'.length c.outputs m.rows m.consts = some d := by
        rw [← hacc, hlen, hL0len]; exact hout
      refine ⟨⟨hn, ⟨?_, ?_⟩, ?_⟩, hG, ?_⟩
      · intro k hk
        have := hwf k hk
        rw [hL0len] at this
        exact this
      · obtain ⟨h1, -, -⟩ := outs_sound c.n (fun _ => false) L' c.outputs m.rows m.consts d hout'
        intro o ho i hi
        have := h1 o ho i hi
        rw [hlen, hL0len] at this
        exact this
      · intro x
        obtain ⟨-, h2, -⟩ := outs_sound c.n x L' c.outputs m.rows m.consts d hout'
        simp only [Circuit.eval, Matrix.apply, ← hn]
        rw [← h2]
        apply List.map_congr_left
        intro o _
        cases o <;> simp [Circuit.outValue, hvals x]
      · obtain ⟨-, -, h3⟩ := outs_sound c.n (fun _ => false) L' c.outputs m.rows m.consts d hout'
        rw [← hd, h3, hdeps]
        simp only [Circuit.depth]
        congr 1

end XorCert
