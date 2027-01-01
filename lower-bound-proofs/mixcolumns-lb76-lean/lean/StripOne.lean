import StripSquare
namespace MC.Cut.Strip.Back
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
variable {W : Nat → Dict} {q : Nat → Nat} {p : Nat}

def mainFee (p : Nat) (W : Nat → Dict) (i : Nat) := L (if i = p then first else diag) (W i)
def nextFee (p : Nat) (W : Nat → Dict) (i : Nat) := cost (W i) - mainFee p W i
def allowance (p : Nat) (W : Nat → Dict) (q : Nat → Nat) (j : Nat) :=
  q j + 4 + mainFee p W j + nextFee p W (prev j)
def need (p j : Nat) := if j = p then 14 else 14 + feeExtra j

theorem feesBoth (p : Nat) (W : Nat → Dict) (i : Nat) :
    mainFee p W i + nextFee p W i = cost (W i) ∧ L step (W i) ≤ nextFee p W i := by
  obtain ⟨_,_,_,_,_,_,a,b,_⟩ := budgets (W i)
  unfold nextFee mainFee;split <;> omega

theorem rotateOne (p : Nat) (W : Nat → Dict) (q : Nat → Nat) :
    (positions.map (allowance p W q)).sum =
      (positions.map q).sum + 32 + (positions.map fun i => cost (W i)).sum := by
  have r := rotate (fun i => q i + 4 + mainFee p W i) (nextFee p W)
  unfold allowance
  rw [r]
  have h (s : List Nat) :
      (s.map fun i => q i + 4 + mainFee p W i + nextFee p W i).sum =
        (s.map q).sum + 4*s.length + (s.map fun i => cost (W i)).sum := by
    induction s with
    | nil => simp
    | cons i s ih =>
      have y := (feesBoth p W i).1
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  rw [h,show positions.length = 8 by decide]

theorem exactAt {l : List Nat} {a b : Nat → Nat} (m : ∀ i ∈ l, a i ≤ b i)
    (t : (l.map b).sum ≤ (l.map a).sum) : ∀ i ∈ l, a i = b i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have x := m _ List.mem_cons_self
    have h : ∀ j ∈ l, a j ≤ b j := fun _ u => m _ (List.mem_cons_of_mem _ u)
    have y := sumTwo l a b (fun _ => 0) (fun j u => h j u)
    rw [zeros (s:=l.map fun _ => 0) (by intro z v;obtain ⟨_,_,rfl⟩ := List.mem_map.mp v;rfl)] at y
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons] at t
    intro j u
    rcases List.mem_cons.mp u with rfl|v
    · omega
    exact ih h (by omega) j v

theorem price87 (s : p = 1 ∨ p = 4) (initial : 14 ≤ L first (W p) + q p + 4)
    (others : ∀ j ∈ positions, j ≠ p → Full W j (q j)) :
    87 ≤ (positions.map fun i => cost (W i)).sum + (positions.map q).sum := by
  have h : ∀ j ∈ positions, need p j ≤ allowance p W q j := by
    intro j m
    unfold need allowance mainFee
    by_cases t : j = p
    · subst j;rw [if_pos rfl,if_pos rfl];omega
    obtain ⟨r,⟨d⟩⟩ := others j m t
    have a := base d
    have b := (feesBoth p W (prev j)).2
    rw [if_neg t,if_neg t];omega
  apply Nat.le_of_not_gt;intro small
  have len : (positions.map (need p)).sum = 118 := by
    rcases s with rfl|rfl <;> native_decide
  have e := exactAt h (by rw [len,rotateOne];omega)
  have z : ∀ j ∈ positions, j ≠ p ∧ prev j ≠ p → Tight W q j := by
    intro j m u
    refine ⟨others j m u.1,?_⟩
    have v := e j m
    unfold allowance need nextFee mainFee at v
    rw [if_neg u.1,if_neg u.1,if_neg u.2] at v
    exact v.symm
  have t := e p (by rcases s with rfl|rfl <;> decide)
  have y : prev p ≠ p := by rcases s with rfl|rfl <;> decide
  unfold allowance need nextFee mainFee at t
  rw [if_pos rfl,if_pos rfl,if_neg y] at t
  have k := (budgets (W (prev p))).2.2.2.2.2.2.2.2
  have d : L diag (W (prev p)) = cost (W (prev p)) := by omega
  rcases s with rfl|rfl
  · exact noOne z d
  exact noFour z d
#print axioms MC.Cut.Strip.Back.price87
end MC.Cut.Strip.Back
