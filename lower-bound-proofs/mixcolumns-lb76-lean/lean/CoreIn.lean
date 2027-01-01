import CoreCatalog
namespace MC.SixBall
open MC.Short MC.Distance
set_option maxHeartbeats 16000000
set_option maxRecDepth 14000
theorem in0 (x : Mask) : W0 x = true ↔ x ∈ L0 := by
  simp only [W0,L0,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in1 (x : Mask) : W1 x = true ↔ x ∈ L1 := by
  simp only [W1,L1,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in2 (x : Mask) : W2 x = true ↔ x ∈ L2 := by
  simp only [W2,L2,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in3 (x : Mask) : W3 x = true ↔ x ∈ L3 := by
  simp only [W3,L3,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in4 (x : Mask) : W4 x = true ↔ x ∈ L4 := by
  simp only [W4,L4,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in5 (x : Mask) : W5 x = true ↔ x ∈ L5 := by
  simp only [W5,L5,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in6 (x : Mask) : W6 x = true ↔ x ∈ L6 := by
  simp only [W6,L6,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem in7 (x : Mask) : W7 x = true ↔ x ∈ L7 := by
  simp only [W7,L7,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false,or_assoc]
  rfl

theorem member (x : Mask) (a : wt x + wt (mix x) ≤ 12) (n : stamp x ≠ 0) :
    x ∈ catalog := by
  have k : label x ≠ 0 := by
    intro e
    apply n
    rw [stamp,tag,e];decide
  have p : pop x + pop (mix x) ≤ 12 := by
    rw [BitVec.le_def,BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) a
  have t := check x p k
  simpa only [includes,Bool.or_eq_true,in0,in1,in2,in3,in4,in5,in6,in7,
    ← List.mem_append,catalog] using t
end MC.SixBall
