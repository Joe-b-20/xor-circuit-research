import Slices
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 20000000
set_option maxRecDepth 13000

theorem membership {x : Mask} (h : valid x) : x ∈ states := by
  have l : x < 4096 := by
    unfold valid at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h;exact h.1.1
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr ?_,?_⟩,h⟩
  · exact (BitVec.lt_def.mp l)
  simp

theorem legal {a b c : Mask} (h : rainbow a b c) : valid (slice 0 a b c) = true := by
  unfold rainbow at h
  unfold valid slice nib
  unfold Mask at *
  bv_decide

theorem project {a b c : Mask} (j : Nat) (h : rainbow a b c) :
    valid (slice j a b c) = true := by
  have m : rainbow (a >>> j) (b >>> j) (c >>> j) := by
    unfold rainbow at *
    simp only [← BitVec.ushiftRight_and_distrib,h.1,h.2,and_self]
  simpa [slice,nib] using legal m

theorem price0 (a b c : Mask) : support (slice 0 a b c) = nib 0 (a ||| b ||| c) := by
  unfold support slice nib
  unfold Mask at *
  bv_decide

theorem price (a b c : Mask) (j : Nat) :
    weight (slice j a b c) = wt (nib j (a ||| b ||| c)) := by
  have t := price0 (a >>> j) (b >>> j) (c >>> j)
  unfold weight
  apply congrArg wt
  simpa [slice,nib,BitVec.ushiftRight_or_distrib] using t

def previous (a b c : Mask) (j : Nat) :=
  if j = 0 then 0 else slice (j-1) a b c

theorem transition_eq {a b c : Mask} (hi : slice 7 a b c = top) {j : Nat} (hj : j < 8) :
    out j (previous a b c j) (slice j a b c) = slice j (mix a) (mix b) (mix c) := by
  have l : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp (config := {decide := true}) only [out,previous,Nat.reduceSub,if_true,if_false] <;>
    unfold carry stay nextByte top slice nib mix xtime rot at * <;> unfold Mask at * <;> bv_decide
end MC.Slices
