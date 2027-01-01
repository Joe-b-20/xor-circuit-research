import Peel
import SliceLift
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000

def partialWt (x : Mask) : Nat → Nat
 | 0 => 0
 | n+1 => partialWt x n + wt (nib n x)

theorem parts (x : Mask) : partialWt x 8 = wt x := by
  have e0 : nib 0 x = nib 0 x := by rfl
  have h0 := peel x
  rw [e0] at h0
  have e1 : nib 0 (rest x) = nib 1 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h1 := peel (rest x)
  rw [e1] at h1
  have e2 : nib 0 (rest (rest x)) = nib 2 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h2 := peel (rest (rest x))
  rw [e2] at h2
  have e3 : nib 0 (rest (rest (rest x))) = nib 3 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h3 := peel (rest (rest (rest x)))
  rw [e3] at h3
  have e4 : nib 0 (rest (rest (rest (rest x)))) = nib 4 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h4 := peel (rest (rest (rest (rest x))))
  rw [e4] at h4
  have e5 : nib 0 (rest (rest (rest (rest (rest x))))) = nib 5 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h5 := peel (rest (rest (rest (rest (rest x)))))
  rw [e5] at h5
  have e6 : nib 0 (rest (rest (rest (rest (rest (rest x)))))) = nib 6 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h6 := peel (rest (rest (rest (rest (rest (rest x))))))
  rw [e6] at h6
  have e7 : nib 0 (rest (rest (rest (rest (rest (rest (rest x))))))) = nib 7 x := by unfold nib rest;unfold Mask at *;bv_decide
  have h7 := peel (rest (rest (rest (rest (rest (rest (rest x)))))))
  rw [e7] at h7
  have last : (rest (rest (rest (rest (rest (rest (rest (rest x)))))))) = 0 := by unfold rest;unfold Mask at *;bv_decide
  rw [last,show wt 0 = 0 by decide] at h7
  simp only [partialWt];omega

theorem rotWt (x : Mask) : wt (rot x) = wt x := by
  have h (j : Nat) (l : j < 8) : wt (nib j (rot x)) = wt (nib j x) := by
    have g : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    apply congrArg BitVec.toNat
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold pop nib rot <;> unfold Mask at * <;> bv_decide
  have ind (n : Nat) (l : n ≤ 8) : partialWt (rot x) n = partialWt x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [partialWt,partialWt,ih (by omega),h n (by omega)]
  rw [← parts,← parts x,ind _ (by decide)]

theorem normalized {a b c : Mask} (x : rainbow a b c) (y : rainbow (mix a) (mix b) (mix c))
    (hi : slice 7 a b c = top) :
    26 ≤ wt (a ||| b ||| c) + wt (mix a ||| mix b ||| mix c) := by
  have chain (j : Nat) (l : j ≤ 8) :
      Path j (previous a b c j)
        (partialWt (a ||| b ||| c) j + partialWt (mix a ||| mix b ||| mix c) j) := by
    induction j with
    | zero => exact Path.start
    | succ j ih =>
      have v := transition_eq hi (show j < 8 by omega)
      have step := Path.more (ih (by omega)) (membership (project j x)) (by rw [v];exact project j y)
      rw [v,price,price] at step
      rw [partialWt,partialWt,show previous a b c (j+1) = slice j a b c by simp [previous],
        Nat.add_add_add_comm,← Nat.add_assoc]
      exact step
  have h := chain 8 (by decide)
  rw [show previous a b c 8 = slice 7 a b c by rfl,hi,parts,parts] at h
  exact atLeast26 h

end MC.Slices
