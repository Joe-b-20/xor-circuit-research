import TenCut
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 2000000
variable {gs : List Gate}

def evenOnly (G : List Gate) := G.filter fun g => decide (1 ≤ ee g)
theorem evenSize (G : List Gate) : ((evenOnly G).length : Int) = Y G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [show Y (g::G) = ee g + Y G by simp [Y],← ih]
    simp only [evenOnly,List.filter_cons,ee]
    split <;> simp <;> omega

/-- If all helpers are anchored and every missing label is engaged,
only even-even gates can pay. At least one missing label is needed. -/
theorem interior (ok : Run true gs)
    (all : (active gs).length = (absent true gs).length) (none : (shadow gs).length = 0) :
    3 ≤ Y gs ∧ 0 < (absent true gs).length := by
  have out : (outsiders gs).length = 0 := by have := split gs;omega
  have odd {x} (m : x ∈ wires gs) (o : oddMask x = true) : Near x 3 :=
    (oddCase m o).resolve_right fun i => by have := List.length_pos_of_mem i;omega
  have even {x} (m : x ∈ wires gs) (o : oddMask x = false) : Near x 4 :=
    (evenCase m o).resolve_right fun i => by have := List.length_pos_of_mem i;omega
  have key (g) (i : g ∈ gs) :
      chargeOf g = 0 ∨ (1 ≤ ee g ∧ 0 < (absent true gs).length) := by
    have inc := allWires ok.1 i
    have a := inc (show g.1 ∈ eqn g by simp [eqn])
    have b := inc (show g.2 ∈ eqn g by simp [eqn])
    have c := inc (show val g ∈ eqn g by simp [eqn])
    have p : (eqn g).Perm [g.1,g.2,val g] := .refl _
    have o : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
    cases m : oddMask g.1 <;> cases n : oddMask g.2 <;> rw [m,n] at o
    · by_cases j : val g ∈ listed true gs
      · exact .inl (quiet p (even a m) (even b n) (pair j) (by decide) (by decide) (by decide) (by decide))
      have v : val g ∈ absent true gs :=
        List.mem_filter.mpr ⟨evenMem true c o,by simp [j]⟩
      exact .inr ⟨by simp [ee,m,n],List.length_pos_of_mem v⟩
    · exact .inl (quiet p (even a m) (odd b n) (odd c o) (by decide) (by decide) (by decide) (by decide))
    · exact .inl (quiet p (odd a m) (even b n) (odd c o) (by decide) (by decide) (by decide) (by decide))
    exact .inl (quiet p (odd a m) (odd b n) (even c o) (by decide) (by decide) (by decide) (by decide))
  constructor
  · have b : 3 ≤ ((evenOnly gs).map chargeOf).length := by
      apply rank ok
      intro g i
      rcases key _ i with v|u
      · rw [v];exact zero _
      exact memberSum (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨i,decide_eq_true u.1⟩,rfl⟩)
    rw [List.length_map] at b
    rw [← evenSize];omega
  apply Classical.byContradiction
  intro fail
  have b : 3 ≤ ([] : Word).length := by
    apply rank ok
    intro g i
    rw [(key _ i).resolve_right fun h => fail h.2]
    exact zero _
  contradiction

def emptyRow (r _ : Nat) : Int := if r = 0 then 1 else 0

theorem shadowCount (gs : List Gate) :
    stat true gs emptyRow = ((shadow gs).length : Int) := by
  unfold stat shadow
  induction helpers true gs with
  | nil => rfl
  | cons x H ih =>
    rw [total_cons,ih,List.filter_cons]
    simp only [emptyRow,decide_eq_true_eq]
    split <;> simp <;> omega

theorem combined (ok : Run true gs) :
    let q := (absent true gs).length
    let a := (active gs).length
    let j := stat true gs emptyRow
    let b := Y gs + HH true gs
    a ≤ q ∧ 0 ≤ j ∧ (a = q → 3 ≤ b ∧ ((Y gs < 3 ∨ q = 0) → 1 ≤ j)) ∧
      (a+1 = q → 3 ≤ b+j) := by
  dsimp only
  rw [shadowCount]
  have s := split gs
  have c := contactCut ok
  refine ⟨by omega,by omega,?_,?_⟩
  · intro v
    rw [show (outsiders gs).length = 0 by omega] at c
    simp only [Int.natCast_zero,Int.mul_zero] at c
    refine ⟨by omega,?_⟩
    intro hyp
    apply Int.le_of_not_gt
    intro no
    have := interior ok v (by omega)
    omega
  intro v
  rw [show (outsiders gs).length = 1 by omega] at c
  simpa using c
end
#print axioms MC.Ten.combined
end MC.Ten
