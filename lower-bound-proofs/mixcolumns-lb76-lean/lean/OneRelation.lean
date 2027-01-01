import PaymentPivot
import SpareRank
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word}

/-- Two changed equations cannot share their entire dependence. Each
    supplies a pivot absent from the other equation. Deleting both labels
    preserves the exterior span, contradicting nullity at most one. -/
theorem oneRelation (p : Valid F) (w : Window B M) (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length+1) (pay : g ∈ F)
    (ac : across F whole B g) (d : mustPay M g) (l : val g &&& M ≠ 0) :
    uniquePayment F B M g := by
  intro h mh c t v
  apply Classical.byContradiction;intro ne
  obtain ⟨a,ma,x,y⟩ := privatePivot p w pay ac d l mh (Ne.symm ne)
  obtain ⟨b,mb,u,z⟩ := privatePivot p w mh c t v pay ne
  have diff : a ≠ b := fun h => z (h ▸ x)
  have first := pivotRank p w pay ac d l x z
  have second := pivotRank p w mh c t v u y
  apply twoSpare nd s cap ma mb diff first
  have swap : (fun j => j != a && j != b) = (fun j => j != b && j != a) := by
    funext j;exact Bool.and_comm _ _
  rw [swap];exact second

end Spill
#print axioms Spill.oneRelation
end
end MC.Cut.Strip.Fold.Triad.Core
