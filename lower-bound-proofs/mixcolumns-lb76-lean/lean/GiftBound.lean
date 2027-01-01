import GiftCore
namespace MC.Gift
set_option maxHeartbeats 0
theorem cert : ∀ x : Val, exhaust x = true := by native_decide
theorem lower [s : Seed] {H : List Val} (w : ∀ t ∈ targets, Reach H t) :
    4 ≤ H.length := by
  apply Nat.le_of_not_gt;intro z
  exact safe 3 (initial w) (by omega) (cert s.v)
end MC.Gift
