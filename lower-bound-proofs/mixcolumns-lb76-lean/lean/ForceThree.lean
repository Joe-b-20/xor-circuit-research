import StrongPlan
import LowMixed
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Exterior
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

theorem forceThree (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    Zones.feeds (MC.Cut.book 7 (stage F)) ∧
    34 + over F ≤ (F.filter charged).length ∧
    (F.filter pure2).length + over F ≤ 3 ∧ Joint.paid F 1 + Joint.paid F 2 + over F ≤ 3 := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨f,c,x,y⟩ := forceFour ok l s
  refine ⟨f,c,?_⟩
  by_cases b : 4 ∈ Exterior.boundary F
  · rw [if_pos (List.contains_iff_mem.mpr b)] at x y;omega
  have h := mixedTwiceLow p s b (by omega)
  have := ShortCover.fedMixed p s f h
  have := branchBill p
  have := generalBranchBill p
  have := visiblePartition F
  have := (Exterior.table p.ok).2
  omega

#print axioms forceThree
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
