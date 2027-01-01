import Slices
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 40000000
set_option maxRecDepth 16000
def rest (x : Mask) := (x >>> 1) &&& 0x7f7f7f7f
theorem peel (x : Mask) : wt x = wt (nib 0 x) + wt (rest x) := by
  have h : pop x = pop (nib 0 x) + pop (rest x) := by
    unfold pop rest nib;unfold Mask at *;bv_decide (config := {timeout := 190})
  have b (y : Mask) : (pop y).toNat ≤ 63 := by
    rw [← show (63 : Mask).toNat = 63 by rfl,← BitVec.le_def]
    unfold pop;unfold Mask at *;bv_decide
  unfold wt
  rw [h,BitVec.toNat_add,Nat.mod_eq_of_lt (by have := b (nib 0 x);have := b (rest x);omega)]
end MC.Slices
