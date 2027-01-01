import CostEleven
import StageCount
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

theorem shortCharge (p : Valid F) (s : Plan88 F) :
    11 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
      (F.filter (outside F)).length + shortCost (Exterior.captured F shortRows).length :=
  ShortCover.shortEleven p (directBound p s)

/-- The two short windows pay for at least eleven helpers and independent
    captures, regardless of their exit multiplicities or order of evaluation. -/
theorem branchPrice (p : Valid F) (s : Plan88 F) :
    37 + (F.filter charged).length + (F.filter pure2).length +
      (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length ∧
    37 + (F.filter charged).length + Joint.paid F 1 + Joint.paid F 2 +
      (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have := branchBill p
  have := generalBranchBill p
  have := shortCharge p s
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  omega

theorem branchClean (p : Valid F) (s : Plan88 F) (c : Clean F [2]) :
    78 ≤ F.length := by
  have := cleanBranchBill p c
  have := shortCharge p s
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  obtain ⟨P,rfl,t,e⟩ := s
  have := paidSeven33 p (Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.1
  omega

/-- A cost-88 plan at physical size 76 must branch at block 2. -/
theorem planBranchTwo (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    2 ∈ branchBlocks F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  apply Classical.byContradiction
  intro z
  by_cases m : 2 ∈ affected F
  · have := forty p s m z
    have := (branchPrice p s).1
    omega
  have c : Clean F [2] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using m)
  have := branchClean p s c
  omega

#print axioms planBranchTwo
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
