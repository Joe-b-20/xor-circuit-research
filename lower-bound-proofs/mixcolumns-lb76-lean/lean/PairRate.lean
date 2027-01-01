import PairTiles
import RankEven
import RankOdd
import RankSteps
import RankFirst
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}

theorem lower (s : t ∈ positions) (d : (primary B).Nodup)
    (p : ∀ x ∈ primary B, Pure x) {l r : Dict} (c : cover l r (tile t j B))
    (k : Kind) (m : mat (tile t j B) = add u v (target k)) (h : MC.Cut.inside u l) :
    due k ≤ (tile t j B).length + L k l + R k r + off k u := by
  have n := nonzero t j B
  have a := distinct (j:=j) s d p
  by_cases z : u = 0
  · rw [z,show add 0 v (target k) = target k by simp [add]] at m
    have b := sound (verified k) (growing k) m n a c
    unfold MC.Cut.Strip.price at b;omega
  have pay (x) (v0 : priceTrial k u v x) : x ≤ (tile t j B).length + (L k l + R k r) := by
    have b := sound v0 (rateUp k u) m n a c
    rwa [chargeIn k _ _ _ h] at b
  unfold off;rw [if_neg z]
  cases k with
  | free => simp [due]
  | diag =>
    by_cases g : ev u
    · have := pay _ (finishRate u g v);simp only [due,if_pos g];omega
    have := pay _ (oddRate u z g v);simp only [due,if_neg g];omega
  | first =>
    have := pay _ (firstRate u z v)
    by_cases g : ev u <;> simp [g,due] at this ⊢ <;> omega
  | step =>
    have := pay _ (stepRate u z v)
    by_cases g : ev u <;> simp [g,due] at this ⊢ <;> omega
  | start =>
    have := pay _ (startRate u z v)
    by_cases g : ev u <;> simp [g,due] at this ⊢ <;> omega

end
end MC.Cut.Strip.RankEdit.Pair
