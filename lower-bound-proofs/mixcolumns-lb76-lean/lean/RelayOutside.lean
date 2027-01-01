import RelayMargin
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
variable {w : Nat}

def bonus (F : List Gate) (r : Nat) :=
  if r = 0 ∨ r = 3 then Joint.paid F r else 0
def reserveAt (F : List Gate) (r : Nat) :=
  if r = 0 ∨ r = 3 then budgetPair F r else (F.filter (Ripple.marked r)).length

theorem pairAmount (a : r = 0 ∨ r = 3) (d : Rate) : amountIn r d = d r + d (r+1) := by
  have e : positions = [0,1,2,3,4,5,6,7] := by decide
  rcases a with rfl|rfl <;> simp [amountIn,e,block,dropHigh]

theorem pairAllowance (P : Bundle.Plan) (a : r = 0 ∨ r = 3) :
    amountIn r (Bundle.size P) + Joint.paid P.root r + 8 +
      L Kind.step (Bundle.W P (prev r)) + Bundle.headPrice P (r+1) ≤
    billAt r + billAt (r+1) + Bundle.toll P r + Bundle.toll P (r+1) := by
  have s : freePos r := by rcases a with rfl|rfl <;> decide
  have l : ¬freePos (prev r) := by rcases a with rfl|rfl <;> decide
  have v : dropHigh (r+1) := by rcases a with rfl|rfl <;> decide
  have u : Joint.fee (stage P.root) r + L Kind.step (Bundle.W P (prev r)) =
      feeAt (stage P.root) r := by
    rw [Joint.fee,feeAt,if_pos s,if_neg l,(budgets _).2.2.1,Nat.add_zero];rfl
  have y : L Kind.first (Bundle.W P (r+1)) ≤ feeAt (stage P.root) (r+1) := by
    rw [feeAt,if_pos v];exact Nat.le_add_right _ _
  rw [pairAmount a];unfold Bundle.toll Bundle.headPrice Bundle.delta Joint.margin;omega

theorem outsidePlan (p : Valid F) (b : Bundle.Valid P) (e : P.root = F) (s : r ∈ blocks) :
    80 + amountIn r (Bundle.size P) + bonus F r ≤ Bundle.totalCost P + reserveAt F r := by
  have c : 83 + Bundle.leftSide P + Bundle.rightSide P ≤ Bundle.totalCost P := Bundle.splitBound b
  by_cases a : r = 0 ∨ r = 3
  · rw [bonus,reserveAt,if_pos a,if_pos a]
    have g := pairAllowance P a
    rw [e] at g
    obtain ⟨u,w⟩ := groupCosts p
    rcases a with rfl|rfl
    · rw [show prev 0 = 7 by decide,show 0+1=1 by decide,show billAt 0=14 by decide,
        show billAt 1=14 by decide] at g
      have := Bundle.exceptLeft b
      unfold Bundle.leftSide at c;omega
    rw [show prev 3 = 2 by decide,show 3+1=4 by decide,show billAt 3=17 by decide,
      show billAt 4=14 by decide] at g
    have h := Bundle.exceptMiddle b
    have d : Bundle.toll P 4 = Joint.margin P.root 4 + Bundle.delta P 4 := rfl
    unfold Bundle.headPrice at g;unfold Bundle.totalTail at h;unfold Bundle.rightSide at c
    omega
  have t : r ∈ Ripple.singles := by simp [blocks] at s;simp [Ripple.singles];omega
  rw [bonus,reserveAt,if_neg a,if_neg a,Ripple.soloAmount t]
  have n := Ripple.required4 p (Ripple.onePosition t).mem
  have u := Bundle.exceptSolo b t
  have h : Bundle.size P r ≤ 10 + Bundle.toll P r := by
    have y : billAt r = 14 := by
      simp [Ripple.singles] at t
      rcases t with rfl|rfl|rfl|rfl <;> decide
    unfold Bundle.toll Bundle.delta;rw [y];omega
  omega

end
end MC.Cut.Strip.Fold
