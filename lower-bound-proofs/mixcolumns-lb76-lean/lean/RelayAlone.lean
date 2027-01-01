import RelayLedger
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
theorem allowance (F : List Gate) (a : r = 0 ∨ r = 3) :
    Routes.size F r + Routes.size F (r+1) + Joint.paid F r + 8 ≤
      billAt r + billAt (r+1) + Routes.toll F r + Routes.toll F (r+1) := by
  have u : Joint.fee (stage F) r ≤ feeAt (stage F) r := by
    have s : freePos r := by rcases a with rfl|rfl <;> decide
    rw [Joint.fee,feeAt,if_pos s,(budgets _).2.2.1]
    omega
  unfold Routes.toll Joint.margin Routes.delta
  omega

theorem paired78 (p : Valid F) (a : r = 0 ∨ r = 3) (f : affected F = [r]) : 78 ≤ F.length := by
  have bill := allowance F a
  have reserve := paidReserve p a f
  have cost : 83 + leftSide F + rightSide F ≤ routedCost F := Routes.splitBound p
  obtain ⟨l,v⟩ := sidePositive p
  obtain ⟨u,w⟩ := groupCosts p
  rcases a with rfl|rfl
  · rw [show billAt 0 = 14 by decide,show billAt (0+1) = 14 by decide] at bill
    unfold leftSide at cost
    rw [show 0+1 = 1 by decide] at bill reserve
    omega
  rw [show billAt 3 = 17 by decide,show billAt (3+1) = 14 by decide] at bill
  unfold rightSide at cost
  rw [show 3+1 = 4 by decide] at bill reserve
  omega

/-- No cap on total routing cost or the number of arrivals. -/
theorem alone78 (p : Valid F) (f : affected F = [r]) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro z
  exact (Nat.not_le_of_gt z) (paired78 p (Ripple.pairedOnly p f (by omega)) f)

theorem twoAffected (p : Valid F) (l : F.length ≤ 77) : 2 ≤ (affected F).length := by
  have d := below78 p l
  have u := Lens.anyBad p (by omega)
  match e : affected F with
  | [] => simp [e] at u
  | [r] => have := alone78 p e;omega
  | _::_::_ => simp

end
end MC.Cut.Strip.Fold
