import DualCode
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {W U : Word} {d : Vector} {D : Test}

theorem countAdd (a : Additive D) (W : Word) (d b : Vector) :
    (support W D (d ⊕ₘ b)).length ≤ (support W D d).length + (support W D b).length := by
  induction W with
  | nil => exact Nat.le_refl 0
  | cons x W ih =>
    simp only [support,List.filter_cons,addV,a _ _] at ih ⊢
    cases p : D (d x) <;> cases q : D (b x) <;> simp only [Bool.xor_true,
      Bool.xor_false,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,
      List.length_cons] <;> omega

theorem countUnit (a : Additive D) (n : W.Nodup) (o : ∀ x ∈ W, oddMask x = true) (x r : Mask) :
    (support W D (unitV x r)).length ≤ if D r && oddMask x then 1 else 0 := by
  rw [codeUnit a n]
  by_cases i : x ∈ W
  · cases h : D r <;> simp [i,o x i]
  simp [i]

theorem countBump (a : Additive D) (n : W.Nodup) (o : ∀ x ∈ W, oddMask x = true)
    (g : Gate) (r : Mask) : (support W D (bump g r)).length ≤ if D r then 2 else 0 := by
  have v := countAdd a W (unitV (val g) r ⊕ₘ unitV g.1 r) (unitV g.2 r)
  have b := countAdd a W (unitV (val g) r) (unitV g.1 r)
  have u := countUnit a n o (val g) r
  have w := countUnit a n o g.1 r
  have z := countUnit a n o g.2 r
  have eq : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  rw [eq] at u
  unfold bump
  cases l : D r <;> cases j : oddMask g.1 <;> cases k : oddMask g.2 <;>
    simp only [l,j,k,Bool.true_and,Bool.false_and,Bool.xor_true,Bool.xor_false,
      Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true] at u w z ⊢ <;> omega

theorem countRecord (rec : Record F d U) (a : Additive D) (n : W.Nodup)
    (o : ∀ x ∈ W, oddMask x = true) :
    (support W D d).length ≤ 2 * (U.filter D).length := by
  induction rec with
  | nil =>
    have v : support W D Reverse.blank = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x _
      exact Bool.eq_false_iff.mp (nullTest a)
    rw [v];exact Nat.le_refl 0
  | @step G b V g r s ih =>
    have l := countAdd a W (bump g r) b
    have w := countBump a n o g r
    rw [List.filter_cons]
    cases k : D r <;> simp only [k,if_true,if_false,Bool.false_eq_true,List.length_cons] at w ⊢ <;> omega

def exposed (t : Bool) (D : Test) := support (core t) D (originKey t)

theorem volume (p : Duality t F T U) (a : Additive D) :
    (exposed t D).length ≤ 2 * mass (!t) T D := by
  have d : (core t).Nodup := by cases t <;> native_decide
  rw [p.bill]
  exact countRecord p.recd a d (boundary_odd t)

theorem boundaryCode (p : Duality t F T U) (a : Additive D) :
    ∃ L : Word, L.Nodup ∧ L ⊆ core t ∧ xx L = 0 ∧ L.Perm (exposed t D) := by
  have d : (core t).Nodup := by cases t <;> native_decide
  have n := wiresND p.fr
  have r := codeZero p.recd a n (fun _ i => allWires p.ok.1 i)
  have m : support (wires F) D (originKey t) ⊆ core t := by
    intro x i
    apply Classical.byContradiction
    intro j
    have q := (List.mem_filter.mp i).2
    rw [away j,nullTest a] at q
    exact Bool.false_ne_true q
  refine ⟨support (wires F) D (originKey t),n.filter _,m,r,?_⟩
  apply List.perm_iff_count.mpr
  intro x
  have n1 : (support (wires F) D (originKey t)).Nodup := n.filter _
  have n2 : (exposed t D).Nodup := by unfold exposed support;exact d.filter _
  rw [n1.count,n2.count]
  suffices (x ∈ support (wires F) D (originKey t) ↔ x ∈ exposed t D) by simp only [this]
  exact ⟨fun i => List.mem_filter.mpr ⟨m i,(List.mem_filter.mp i).2⟩,
    fun i => List.mem_filter.mpr ⟨p.ok.2 (List.mem_filter.mp i).1,(List.mem_filter.mp i).2⟩⟩
end MC.Dual
