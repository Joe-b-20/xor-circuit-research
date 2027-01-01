import Density
namespace MC.Distance
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
def wt (x : Mask) := (pop x).toNat
theorem sub (x y : Mask) : wt (x ^^^ y) ≤ wt x + wt y := by
  have b : pop (x ^^^ y) ≤ pop x + pop y := by
    unfold pop;unfold Mask at *;bv_decide (config := {timeout := 600})
  unfold wt
  rw [BitVec.le_def,BitVec.toNat_add] at b
  exact Nat.le_trans b (Nat.mod_le _ _)
def tag (x : Mask) :=
  let a := label x
  ((a >>> 3) &&& 16) ^^^ ((a >>> 10) &&& 32) ^^^ ((a >>> 17) &&& 64)
theorem tagAdd (x y : Mask) : tag (x ^^^ y) = tag x ^^^ tag y := by
  unfold tag label rot;unfold Mask at *;bv_decide
theorem tiny {x y : Mask} (eq : mix x ^^^ y = 0) (l : wt x + wt y < 12) :
    tag x = 0 := by
  have e := congrArg (mix x ^^^ ·) eq
  dsimp only at e
  rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at e
  simp at e
  subst y
  have q := far x (by
    rw [BitVec.lt_def,BitVec.toNat_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) l)
  unfold tag;rw [q];rfl
end MC.Distance
