import SideTune
import JointHelpers

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {F : List Gate} {i j : Nat}

/-- Every wire belongs to the specified palette under this tuning. -/
def ClosedOn (F : List Gate) (i j : Nat) (f : Nib → Nib) (H : List MC.Side.Val) :=
  ∀ x ∈ wires F, Triple.tuned j i f x ∈ MC.Side.base ++ MC.Side.targets ++ H

/-- All eight nontrivial low targets are generated from singleton nibbles
by the actual gates with three nonzero projections. Zero projections
may be ignored because XOR with zero preserves the other parent. -/
theorem triangleClosure (p : Valid F) (s : Triple.Pair i j) {P : Nib → Prop}
    (base : ∀ x ∈ ([1,2,4,8] : List Nib), P x)
    (step : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      P (nib j g.1) → P (nib j g.2) → P (nib j (val g))) :
    ∀ x ∈ ([3,6,12,9,14,13,11,7] : List Nib), P x := by
  have start : inputs.all (fun x => nib j x == 0 || ([1,2,4,8] : List Nib).contains (nib j x)) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  have reach (x) (m : x ∈ wires F) : nib j x ≠ 0 → P (nib j x) := by
    apply ancestors (P := fun y => nib j y ≠ 0 → P (nib j y)) p.ok.1 _ _ m
    · intro y my _ nz
      have u := Bool.or_eq_true_iff.mp (List.all_eq_true.mp start _ my)
      exact base _ (List.contains_iff_mem.mp (u.resolve_left (fun e => nz (beq_iff_eq.mp e))))
    intro g mg l r nz
    have eq : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor j g.1 g.2
    by_cases a : nib j g.1 = 0
    · simp only [eq,a,show ∀ x : Nib, 0 ^^^ x = x from fun _ => BitVec.zero_xor] at nz ⊢
      exact r nz
    by_cases b : nib j g.2 = 0
    · simp only [eq,b,show ∀ x : Nib, x ^^^ 0 = x from fun _ => BitVec.xor_zero] at nz ⊢
      exact l nz
    exact step _ mg nz a b (l a) (r b)
  have sub : ([3,6,12,9,14,13,11,7] : List Nib).all (outputs.map (nib j)).contains := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp sub _ m))
  exact reach y (p.ok.2 _ my) (fun e => by rw [e] at m;revert m;decide)

/-- A list closed under a relation containing the actual nonzero
triangles therefore contains every required low target. -/
theorem triangleList (p : Valid F) (s : Triple.Pair i j)
    (R : Nib → Nib → Nib → Prop) (A : List Nib)
    (hit : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      R (nib j (val g)) (nib j g.1) (nib j g.2))
    (base : [1,2,4,8] ⊆ A)
    (step : ∀ z x y, R z x y → x ∈ A → y ∈ A → z ∈ A) :
    [3,6,12,9,14,13,11,7] ⊆ A :=
  triangleClosure p s (P := fun x => x ∈ A) (fun _ m => base m)
    (fun g mg z a b => step _ _ _ (hit g mg z a b))

end MC.Cut.Strip.Fold.Triad.TwoGap
