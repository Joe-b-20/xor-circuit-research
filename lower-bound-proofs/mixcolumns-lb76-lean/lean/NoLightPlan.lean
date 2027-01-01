import MixedSeen

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior ShortCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- The local nine-transfer bound rules out all light forms at block 2. -/
theorem noLightPlan (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F) (light : Drop.Light F 2) :
    False := noLowBudget p l s (lightNine p l s light)

theorem planSavingFour (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F) :
    CanSave F 2 4 := by
  have m : 2 ∈ affected F := (List.mem_filter.mp (planBranchTwo p.ok l s)).1
  apply Classical.byContradiction
  intro n
  exact noLightPlan p l s (Beyond.shape p m (fun k a =>
    Nat.le_of_not_gt (fun h => n (Trail.shrink a (by omega)))))

theorem noSaturation (ok : Computes F) (l : F.length ≤ 76) (sat : Saturated F) : False := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have s := planOfSat sat
  have m : 2 ∈ affected F := (List.mem_filter.mp (planBranchTwo ok l s)).1
  exact noLightPlan p l s (sat.2.2 _ m)

#print axioms noSaturation
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
