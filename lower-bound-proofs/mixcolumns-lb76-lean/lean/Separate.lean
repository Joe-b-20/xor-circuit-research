import Weights
namespace MC.Distance
set_option maxHeartbeats 30000000
set_option maxRecDepth 16000

theorem strict {x y : Mask} (nz : x &&& y ≠ 0) : wt (x ^^^ y) < wt x + wt y := by
  have b : pop (x ^^^ y) < pop x + pop y := by
    unfold pop;unfold Mask at *;bv_decide (config := {timeout := 600})
  unfold wt
  rw [BitVec.lt_def,BitVec.toNat_add] at b
  exact Nat.lt_of_lt_of_le b (Nat.mod_le _ _)
end MC.Distance
