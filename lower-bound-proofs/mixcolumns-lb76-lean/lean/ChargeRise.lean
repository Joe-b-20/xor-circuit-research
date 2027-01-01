import SevenLarge
import ShearSeven
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Seventh (incoming)
open TwoGap
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- A mixed circuit with two mixed helpers and at most twenty-seven live
gates must realize at least eight distinct mixed low pairs. -/
theorem eightMixed (p : Valid F) (n : (F.filter Triple.live).length ≤ 27)
    (m : 2 ≤ (M F 0 3).length) {U : List (Nib × Nib)}
    (h : (M F 0 3).map (fun g => lowKey (val g)) ⊆ U) : 8 ≤ U.length := by
  obtain ⟨a,b⟩ := sevenLarge p n m
  exact Nat.le_of_not_gt (fun d => sevenSmall p a b h (by omega))

/-- Every submitted program needs at least 33 different new visible keys,
even with arbitrary mixing of the two low stripes. -/
theorem overCost33 (ok : Computes F) : over F + 33 ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨G,p,n,m,U,h,k⟩ := shearSeven ok (by omega)
  have := eightMixed p n m h
  omega

theorem charge33 (ok : Computes F) : 33 ≤ (F.filter charged).length :=
  Nat.le_trans (Nat.le_add_left _ _) (overCost33 ok)

theorem overVisible33 (ok : Computes F) :
    over F + (F.filter incoming).length + 33 ≤ visible F := by
  have a := overCost33 ok
  rw [split_charge] at a
  have := Seventh.counts F
  unfold visible
  omega

theorem overPrice47 (ok : Computes F) :
    over F + 47 + cost (captured F localRows).length ≤ visible F ∧
    over F + 47 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ visible F := by
  obtain ⟨a,b⟩ := table ok
  have c := overVisible33 ok
  exact ⟨by omega,by omega⟩

theorem joint50 (ok : Computes F) : 50 ≤ visible F + (F.filter TwoHoles.aux2).length := by
  apply Nat.le_of_not_gt;intro low
  have := (floor49Any ok (by omega)).1
  have := overCost33 ok
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
