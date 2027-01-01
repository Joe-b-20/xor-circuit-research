import ForceThree
import NoTight
import QuietLow
import TwoPure
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Exterior
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate}

/-- At 76 physical gates every cost-88 plan must contain mask 4
    in the exterior boundary. Otherwise the mixed gates would
    force a circular dependence between a short row and a row of block 2. -/
theorem forceBoundary (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    4 ∈ Exterior.boundary F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  apply Classical.byContradiction;intro b
  have t := forceThree ok l s
  have h := sixMixedLow p s b (by omega)
  obtain ⟨u,v,r,w,c,d⟩ := ShortCover.forceTight p l s (twoPure p s) h
  exact ShortCover.noTight p r v w c d (fun _ j m => twoHasMixed p s b (by omega) j m)

#print axioms forceBoundary
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
