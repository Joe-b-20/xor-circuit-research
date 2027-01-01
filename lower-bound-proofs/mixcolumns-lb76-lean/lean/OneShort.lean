import LowTransfers
import HighCost
import OutsideTwo
import TriangleExits
import LocalQuiet
import Allocation

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- The short route that is not clean has at most one channel and no fork.
    The bound on incoming gates counts an extra direction when a fifth
    output is made by visible cancellation. -/
theorem shortBudget (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (split : 5 ∈ affected F ∧ 5 ∉ branchBlocks F ∧ Clean F [6] ∨
      6 ∈ affected F ∧ 6 ∉ branchBlocks F ∧ Clean F [5]) :
    over F = 0 ∧ (F.filter pure2).length ≤ 2 ∧
    (F.filter Seventh.incoming).length ≤ 15 + (if Pay F 5 then 1 else 0) := by
  have t := tightPlan p.ok l s
  have z := t.charge
  have q := t.pure.1
  have v := visiblePartition F
  have r := ShortPrice.rankFee p
  rw [if_pos (List.contains_iff_mem.mpr t.boundary4)] at r
  rcases split with ⟨m,b,c⟩|⟨m,b,c⟩
  · have a := pairBill p s false c
    by_cases y : Pay F 5
    · have := weak5 p m b
      rw [if_pos y] at r ⊢
      omega
    have := strong5 p m b (ShortPrice.noPay y)
    rw [if_neg y] at r ⊢
    omega
  have a := pairBill p s true c
  have e := weak6 p m b
  have j : (F.filter loc6).length ≤ (F.filter (extra true)).length :=
    subLen ((gatesND p.fr).filter _) (fun _ u => List.mem_filter.mpr
      ⟨(List.mem_filter.mp u).1,(Bool.and_eq_true_iff.mp (List.mem_filter.mp u).2).1⟩)
  omega

/-- For either orientation of the clean and unbranched short routes,
    the second block cannot have any of the three possible light forms. -/
theorem noLightTwo (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (split : 5 ∈ affected F ∧ 5 ∉ branchBlocks F ∧ Clean F [6] ∨
      6 ∈ affected F ∧ 6 ∉ branchBlocks F ∧ Clean F [5]) : ¬Drop.Light F 2 := by
  obtain ⟨z,j,q⟩ := shortBudget p l s split
  have off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2 :=
    fun _ m v => forcedOutside2 p s j m v
  intro light
  have u : Bridge.DoubleEntry F 2 ∨ ∃ w Y, Bridge.Uniform F 2 w Y := by
    rcases light with t|t|t
    · exact .inl t
    · exact .inr t
    exact False.elim (noTriangle2 p t off)
  have t := onlyLocalQuiet p l s u off
  have a := nineLocal p z j t off
  have b := highCost p
  omega

/-- In the presence of an 88-cost plan, any clean/flat short pair forces
    a saving of at least four in block 2. -/
theorem saveFourTwo (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (split : 5 ∈ affected F ∧ 5 ∉ branchBlocks F ∧ Clean F [6] ∨
      6 ∈ affected F ∧ 6 ∉ branchBlocks F ∧ Clean F [5]) :
    CanSave F 2 4 := by
  have m : 2 ∈ affected F := (List.mem_filter.mp (planBranchTwo p.ok l s)).1
  apply Classical.byContradiction
  intro n
  exact noLightTwo p l s split (Beyond.shape p m (fun k a =>
    Nat.le_of_not_gt (fun h => n (Trail.shrink a (by omega)))))

theorem noOneShort (ok : Computes F) (l : F.length ≤ 76)
    (sat : Saturated F) (b : branchBlocks F = [2])
    (split : 5 ∈ affected F ∧ Clean F [6] ∨ 6 ∈ affected F ∧ Clean F [5]) : False := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have s := planOfSat sat
  have m : 2 ∈ affected F := (List.mem_filter.mp (planBranchTwo ok l s)).1
  refine noLightTwo p l s ?_ (sat.2.2 _ m)
  rcases split with ⟨a,c⟩|⟨a,c⟩
  · exact .inl ⟨a,by simp [b],c⟩
  exact .inr ⟨a,by simp [b],c⟩

#print axioms noOneShort
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
