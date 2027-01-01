import Ten
namespace MC.SixBall
open MC.Short MC.Distance MC.Ten
set_option maxHeartbeats 14000000
set_option maxRecDepth 9000

theorem disjoint (x y : Mask) (a : wt (x ^^^ y) = wt x + wt y) : x &&& y = 0 := by
  have v : pop (x ^^^ y) = pop x + pop y := by
    apply BitVec.eq_of_toNat_eq
    unfold wt at a
    rw [BitVec.toNat_add,← a,Nat.mod_eq_of_lt (BitVec.isLt _)]
  clear a
  unfold pop at *
  unfold Mask at *
  bv_decide (config := {timeout := 300})
#print axioms MC.SixBall.disjoint
end MC.SixBall
