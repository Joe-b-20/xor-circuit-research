import Visible46
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Seventh (incoming highOnly)
open TwoGap
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem charge32 (p : Valid F) : 32 ≤ (F.filter charged).length := by
  rw [split_charge]
  have := jointTen p
  have := highFour p
  have := Triple.sixteen p
  have := Triple.extraCost F
  by_cases n : (F.filter Triple.helper).length ≤ 10
  · have := Shear.seven p n
    omega
  by_cases d : (F.filter highOnly).length ≤ 4
  · have := Shear.highTradeoff p d
    omega
  omega

theorem overCost32 (ok : Computes F) : over F + 32 ≤ (F.filter charged).length := by
  obtain ⟨G,v,_,q⟩ := overWitness ok
  have := charge32 v
  omega

theorem overVisible32 (ok : Computes F) :
    over F + (F.filter incoming).length + 32 ≤ visible F := by
  have a := overCost32 ok
  rw [split_charge] at a
  have := Seventh.counts F
  unfold visible
  omega

theorem overPrice46 (ok : Computes F) :
    over F + 46 + cost (captured F localRows).length ≤ visible F ∧
    over F + 46 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ visible F := by
  obtain ⟨a,b⟩ := table ok
  have c := overVisible32 ok
  exact ⟨by omega,by omega⟩

theorem equality32 (p : Valid F) (n : (F.filter charged).length ≤ 32) :
    (F.filter charged).length = 32 ∧
    (((F.filter Triple.helper).length = 11 ∧ (F.filter highOnly).length = 5) ∨
     ((F.filter Triple.helper).length = 12 ∧ (F.filter highOnly).length = 4)) := by
  have lo := charge32 p
  refine ⟨by omega,?_⟩
  rw [split_charge] at n
  have := jointTen p
  have := highFour p
  have := Triple.sixteen p
  have := Triple.extraCost F
  by_cases k : (F.filter Triple.helper).length ≤ 10
  · have := Shear.seven p k
    omega
  by_cases d : (F.filter highOnly).length ≤ 4
  · have := Shear.highTradeoff p d
    omega
  omega

theorem atFloor46 (p : Valid F) (l : visible F ≤ 46) :
    visible F = 46 ∧ over F = 0 ∧ (F.filter incoming).length = 14 ∧
    (F.filter charged).length = 32 ∧
    (((F.filter Triple.helper).length = 11 ∧ (F.filter highOnly).length = 5) ∨
     ((F.filter Triple.helper).length = 12 ∧ (F.filter highOnly).length = 4)) ∧
    (captured F localRows).length = 0 ∧ 12 ≤ (F.filter (hard localRows)).length := by
  have a := overVisible32 p.ok
  have b := fourteen p.ok
  have c := (overPrice46 p.ok).1
  have d := (hardRows p.ok).1
  have y : (captured F localRows).length = 0 := by
    unfold cost at c
    repeat' first | omega | split at c
  obtain ⟨q,t⟩ := equality32 p (by
    rw [split_charge]
    have := Seventh.counts F
    unfold visible at l
    omega)
  exact ⟨by omega,by omega,by omega,q,t,y,by omega⟩

#print axioms overPrice46
end
end MC.Cut.Strip.Fold.Triad.Exterior
