import RightChain
import RightArea
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Back
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
variable {F : List Gate} {q : Nat → Nat}

/-- When both pairs can be charged, a total of two extra gates would force
the left pair to use a dictionary for which its budget is insufficient. -/
theorem charge (fr : Fresh F) (a b : Nat)
    (g : ∀ i, i = 2 ∨ i = 3 → Full (fun j => book j (stage F)) i (q i))
    (d : Nat → Nat) (e : ∀ j, d j = feeAt (stage F) j + q j + 4 - billAt j)
    (x : d 1 = 0 ∨ book 1 (stage F) ∈ nearSet → 2 ≤ margin F 0 + a + d 0 + d 1)
    (y : b = 0 → d 4 = 0 → 2 ≤ margin F 3 + d 3) :
    3 ≤ unused F + (a + b) + (positions.map d).sum := by
  have m := (margins fr).1
  rw [show positions = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  apply Nat.le_of_not_gt;intro small
  have t : 1 ≤ margin F 0 + a + d 0 + d 1 := by
    by_cases s : d 1 = 0
    · have := x (.inl s);omega
    omega
  have r : 1 ≤ b + d 4 := by
    by_cases s : b = 0 ∧ d 4 = 0
    · have := y s.1 s.2;omega
    omega
  have v := reach (q:=q) fr (by omega) g (by have := e 2;omega) (by have := e 3;omega)
  have := x (.inr v);omega

theorem firstCap (I : Word) (j : Nat) (s : special j) (q : Nat)
    (u : feeAt I j + q + 4 - billAt j ≤ 1) : L Kind.first (book j I) + q ≤ 11 := by
  have a : dropHigh j := by rcases s with rfl|rfl <;> decide
  have b : freePos (prev j) := by rcases s with rfl|rfl <;> decide
  rw [billAt,if_pos a,feeAt,if_pos a,if_pos b,(budgets _).2.2.1,Nat.add_zero] at u
  omega
end MC.Cut.Strip.Right
