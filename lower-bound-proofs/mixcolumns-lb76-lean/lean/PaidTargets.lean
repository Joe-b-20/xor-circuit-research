import PairNames
namespace MC.Gift
def prepaid (x a b : Val) (n : Nat) :=
  letI : Seed := ⟨x⟩
  scan n (b::a::known)
set_option maxHeartbeats 0
theorem allOutputs : ∀ x ∈ targets, ∀ a ∈ pairs1, ∀ b ∈ pairs2, prepaid x a b 3 = true := by native_decide
theorem allGifts : ∀ x : Val, ∀ a ∈ pairs1, ∀ b ∈ pairs2, prepaid x a b 2 = true := by native_decide
end MC.Gift
