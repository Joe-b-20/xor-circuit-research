import TwoAxisFork
import Model

namespace MC.Side.TwoAxisTable
open OneHeight (N low alphabet)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

/-- The chronological obstruction works for any two additive four-bit
    labels and any additive eight-bit observation having the first label
    as its low half. Parity is a bit that is additive on each gate. -/
theorem path {F : List Gate} {a b u v : N} {H : List Val}
    (X Y : Mask → N) (Z : Mask → Val) (odd : Mask → Bool)
    (wf : wellFormed F) (m : H ∈ Optimal.table)
    (project : ∀ x, low (Z x) = X x)
    (lin : ∀ g : Gate,
      X (val g) = X g.1 ^^^ X g.2 ∧ Y (val g) = Y g.1 ^^^ Y g.2 ∧
      Z (val g) = Z g.1 ^^^ Z g.2 ∧ odd (val g) = (odd g.1 ^^ odd g.2))
    (atInput : ∀ x ∈ inputs, odd x = false ∨ X x ≠ 0 → Z x ∈ starts)
    (off : ∀ x ∈ wires F, X x = 0 → Y x = 0 → odd x = false → Z x = 0)
    (pure : ∀ x ∈ wires F, X x ≠ 0 → Y x = 0 → Z x ∈ alphabet H ∧ odd x = false)
    (diff : u ≠ v)
    (labels : ∀ x ∈ wires F, X x ≠ 0 → Y x ≠ 0 →
      (X x = a ∧ Y x = u) ∨ (X x = b ∧ Y x = v)) :
    ¬ (∀ t ∈ targets, ∃ x ∈ wires F, Y x = 0 ∧ odd x = false ∧ Z x = t) := by
  obtain ⟨A,init,bad,closed⟩ := barrier a b H m
  let known (x : Mask) := ∃ y ∈ A, low y = X x
  let invariant (x : Mask) :=
    (Y x = 0 → odd x = false → Z x ∈ A) ∧ (X x ≠ 0 → known x)
  have read (x : Mask) (h : Z x ∈ A) : known x := ⟨_,h,project x⟩
  have step (g : Gate) (q : val g ∈ wires F) (h : g.1 ∈ wires F) (k : g.2 ∈ wires F)
      (l : invariant g.1) (r : invariant g.2) : invariant (val g) := by
    obtain ⟨iv,jv,fv,ov⟩ := lin g
    have inheritLow (nz : X (val g) ≠ 0) (d : Y (val g) ≠ 0 ∨ Y g.1 ≠ 0) :
        known (val g) ∧ (Y (val g) = 0 → X (val g) = a ∨ X (val g) = b) := by
      have tri := fun a b => triangle diff nz a b (labels _ q nz) (labels _ h a) (labels _ k b) iv jv
      exact inheritance nz d iv jv (labels _ h) (labels _ k) tri l.2 r.2
    have enough (z : Y (val g) = 0) (o : odd (val g) = false) : Z (val g) ∈ A := by
      by_cases nz : X (val g) = 0
      · rw [off _ q nz z o];exact init List.mem_cons_self
      apply closed _ (pure _ q nz z).1
      apply Bool.or_eq_true_iff.mpr
      by_cases zl : Y g.1 = 0
      · right
        have zr : Y g.2 = 0 := by bv_decide
        have eq : odd g.1 = odd g.2 := by bv_decide
        have ol : odd g.1 = false := by
          by_cases e : X g.1 = 0
          · exact eq.trans (pure _ k (by bv_decide) zr).2
          exact (pure _ h e zl).2
        apply List.any_eq_true.mpr
        refine ⟨_,l.1 zl ol,List.contains_iff_mem.mpr ?_⟩
        rw [fv,show Z g.1 ^^^ Z g.2 ^^^ Z g.1 = Z g.2 by bv_decide]
        exact r.1 zr (eq.symm.trans ol)
      left
      obtain ⟨⟨y,t,e⟩,f⟩ := inheritLow nz (.inr zl)
      refine Bool.and_eq_true_iff.mpr ⟨?_,List.any_eq_true.mpr
        ⟨y,t,beq_iff_eq.mpr (e.trans (project _).symm)⟩⟩
      rw [project]
      exact Bool.or_eq_true_iff.mpr ((f z).imp beq_iff_eq.mpr beq_iff_eq.mpr)
    refine ⟨enough,fun nz => ?_⟩
    by_cases z : Y (val g) = 0
    · exact read _ (enough z (pure _ q nz z).2)
    exact (inheritLow nz (.inl z)).1
  have reach (G : List Gate) (s : wires G ⊆ wires F) (w : wellFormed G) :
      ∀ x ∈ wires G, invariant x := by
    induction G with
    | nil =>
      intro y h
      have t := atInput y h
      exact ⟨fun _ o => init (t (.inl o)),fun n => read _ (init (t (.inr n)))⟩
    | cons g G ih =>
      obtain ⟨⟨a,b⟩,r⟩ := wf_cons.mp w
      obtain ⟨u,v⟩ := List.cons_subset.mp s
      have h := ih v r
      intro x m
      rcases List.mem_cons.mp m with rfl|k
      · exact step g u (v a) (v b) (h _ a) (h _ b)
      exact h _ k
  intro all
  apply bad
  intro t w
  obtain ⟨x,u,z,o,rfl⟩ := all _ w
  exact (reach F (List.Subset.refl _) wf _ u).1 z o
end MC.Side.TwoAxisTable
