import HybridChoice

namespace MC.Cut.Strip.Fold.Triad.Hybrid
open Exterior (key)
open MC.QuietGauge (free)
open MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Assign any input bit or zero to each active bit. This yields a linear
    substitution to apply inside the blocked part of a replay. -/
def combine (h : Nat → Mask) (x : Mask) : Nat → Mask
  | 0 => 0
  | n+1 => (if x.getLsbD n then h n else 0) ^^^ combine h x n

private theorem combineZero (h : Nat → Mask) (n : Nat) : combine h 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [combine,ih];simp

private theorem combineAdd (h : Nat → Mask) (x y : Mask) (n : Nat) :
    combine h (x ^^^ y) n = combine h x n ^^^ combine h y n := by
  induction n with
  | zero => rw [combine,combine,combine];simp
  | succ n ih =>
    simp only [combine,ih,BitVec.getLsbD_xor]
    cases x.getLsbD n <;> cases y.getLsbD n <;> simp <;> bv_decide

private theorem combineUnit (h : Nat → Mask) (i n : Nat) (b : i < 32) :
    combine h (unit i) n = if i < n then h i else 0 := by
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    have bit : (unit i).getLsbD n = decide (i = n) := by
      apply Bool.eq_iff_iff.mpr
      simp [unit];omega
    rw [combine,ih,bit]
    by_cases u : i = n
    · subst n;simp
    simp [u,show i < n+1 ↔ i < n by omega]

def substitute (h : Nat → Mask) (allowed : ∀ i < 32, free (h i)) : Fallback where
  offset k := k ^^^ combine h k 32
  zero := by rw [combineZero];simp
  add := by intro x y;rw [combineAdd];bv_decide
  init := by
    intro x m
    have table : inputs.all (fun y => decide (key y = y ∨ key y = 0)) := by native_decide
    rcases of_decide_eq_true (List.all_eq_true.mp table x m) with k|k
    · obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
      have l := List.mem_range.mp b
      rw [k,combineUnit h _ _ l,if_pos l,←BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
      exact allowed i l
    rw [k,combineZero]
    exact .inr (by simpa using m)

theorem substitutions {F : List Gate} (ok : Computes F) (h : Nat → Mask) (a : ∀ i < 32, free (h i)) :
    34 + saved (pick (substitute h a) F) F ≤ F.length := everyFallback ok _

end MC.Cut.Strip.Fold.Triad.Hybrid
