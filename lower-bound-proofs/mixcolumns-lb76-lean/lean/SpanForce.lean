import SpanPool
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
structure Two (F : List Gate) (X Y : Mask) : Prop where
  good : Valid F
  a : Foreign F X
  b : Foreign F Y
  sep : X ≠ Y
  laneX : localTo 7 X
  laneY : localTo 7 Y
  flat : Flat F X Y

theorem Two.only (z : Two F X Y) : Only F 7 := by
  intro x m
  rcases z.flat x m with h|h|h|h <;> rw [h]
  · exact (Ripple.oneSpace 7).1
  · exact z.laneX
  · exact z.laneY
  exact (Ripple.oneSpace 7).2 z.laneX z.laneY

theorem Two.bound (z : Two F X Y) (e : Edit F ρ) :
    87 + savings F ρ ≤ F.length + damages ρ 1 + damages ρ 3 + damages ρ 4 + damages ρ 7 := by
  have k := z.flat.bill z.good e (foreignInfo z.good z.a).1 (foreignInfo z.good z.b).1
  rw [splitBill z.good z.only e] at k
  omega

theorem Two.active (z : Two F X Y) (e : Edit F ρ) (l : F.length ≤ 76) :
    0 < (pool F 0).length ∧ 0 < (pool F 3).length ∧ 0 < (pool F 7).length ∧
    3 ≤ savings F ρ ∧ 14 ≤ Ripple.changed ρ ∧ savings F ρ ≤ 5 ∧
    2 ≤ damages ρ 1 ∧ 2 ≤ damages ρ 3 ∧ 2 ≤ damages ρ 4 ∧ 2 ≤ damages ρ 7 := by
  have u := poolSum z.good z.only e
  have w := z.bound e
  have v := splitBill z.good z.only e
  have a : damages ρ 1 ≤ 4 * (pool F 0).length := perGroup z.good z.only e (by decide : 1 ∈ positions)
  have b : damages ρ 3 ≤ 4 * (pool F 3).length := perGroup z.good z.only e (by decide : 3 ∈ positions)
  have c : damages ρ 7 ≤ 4 * (pool F 7).length := perGroup z.good z.only e (by decide : 7 ∈ positions)
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have f := wrongSize ρ (by decide : 3 ∈ positions)
  have g := wrongSize ρ (by decide : 4 ∈ positions)
  have h := wrongSize ρ (by decide : 7 ∈ positions)
  have k : 3 ≤ savings F ρ := by
    by_cases x : (pool F 0).length = 0 <;> by_cases y : (pool F 3).length = 0 <;>
      by_cases t : (pool F 7).length = 0 <;> omega
  omega

theorem Two.noLine (z : Two F X Y) (e : Edit F ρ) (l : F.length ≤ 76)
    (a : T ∈ stage F) (t : localTo 7 T) (nz : T ≠ 0)
    (d : ∀ i ∈ positions, block i = 3 → Mono ρ i T) : False := by
  obtain ⟨t0,t3,t7,_⟩ := z.active e l
  have H := poolSum z.good z.only e
  have A := wrongSize ρ (by decide : 1 ∈ positions)
  have B := wrongSize ρ (by decide : 7 ∈ positions)
  have y := midCost z.good z.only e a t nz d (l:=if Outside F ρ then 0 else 1)
    (fun _ => outsidePrice z.good e z.flat (foreignInfo z.good z.a).1
      (foreignInfo z.good z.b).1 z.laneX z.laneY)
  split at y
  · omega
  next n => exact n (cheapOutside z.good z.only e (by omega) (by omega))

theorem Two.tight (z : Two F X Y) (e : Edit F ρ) (l : F.length ≤ 76) :
    2 ≤ (pool F 3).length ∧ 4 ≤ savings F ρ ∧ savings F ρ ≤ 5 ∧
    15 ≤ Ripple.changed ρ ∧ 3 ≤ damages ρ 1 ∧ 3 ≤ damages ρ 3 ∧
      3 ≤ damages ρ 4 ∧ 3 ≤ damages ρ 7 := by
  obtain ⟨a,b,c,_⟩ := z.active e l
  have r : 2 ≤ (pool F 3).length := by
    apply Nat.le_of_not_gt;intro n
    obtain ⟨T,k,t,h,d⟩ := oneMono z.good z.only e (show (pool F 3).length = 1 by omega)
    exact z.noLine e l k t h d
  have u := poolSum z.good z.only e
  have w := z.bound e
  have v := splitBill z.good z.only e
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have f := wrongSize ρ (by decide : 3 ∈ positions)
  have g := wrongSize ρ (by decide : 4 ∈ positions)
  have h := wrongSize ρ (by decide : 7 ∈ positions)
  omega
end SpanX

end
end MC.Cut.Strip.Fold
