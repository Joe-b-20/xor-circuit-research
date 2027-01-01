import PureCount
namespace MC.Side.PureCount

def Need (p d e u : Nat) : Prop :=
    d ≤ u ∧ min (6-p) 4 ≤ d ∧ (p ≤ 2 →
      2*(toll p + 4) ≤ 2*d + (u-e+1)*(u-e) ∧
      2*(toll p + 4) ≤ 2*d + d*(d-1))

instance (p d e u : Nat) : Decidable (Need p d e u) := by unfold Need;infer_instance

def OddRoom (p q u : Nat) : Nat :=
  (13-p-q-u+1)*(13-p-q-u+1) + 4*(if p ≤ 2 then p else 0) + 4*(if q ≤ 2 then q else 0)

/-- The column bounds and eight required odd offsets are incompatible
    for every possible distribution of the thirteen helpers. -/
theorem incompatible (p q u d e : Nat) (a : p ≤ 4) (b : q ≤ 4) (c : u ≤ 13)
    (left : Need p d e u) (right : Need q e d u) (odd : 32 ≤ OddRoom p q u) : False := by
  have tab : ∀ p ∈ List.range 5, ∀ q ∈ List.range 5, ∀ u ∈ List.range 14,
      32 ≤ OddRoom p q u → ∀ d ∈ List.range (u+1), ∀ e ∈ List.range (u+1),
        Need p d e u → ¬Need q e d u := by native_decide
  have f := left.1
  have g := right.1
  exact tab p (List.mem_range.mpr (by omega)) q (List.mem_range.mpr (by omega)) u (List.mem_range.mpr (by omega))
    odd d (List.mem_range.mpr (by omega)) e (List.mem_range.mpr (by omega)) left right
end MC.Side.PureCount
