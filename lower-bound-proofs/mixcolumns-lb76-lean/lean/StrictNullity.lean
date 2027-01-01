import SaturatedClique
import TwoPayments
import DoubleRank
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
variable {M : Mask} {I : Word} {a b c f : Gate}

/-- For any exterior basis that leaves at least two surplus labels, the
    single-label and pair-label slots cannot all be occupied. -/
theorem strictSurplus (p : Trim.Timely F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup)
    (n : 2 ≤ (surplus F B M L).length) :
    2 * (altered F B M).length < (surplus F B M L).length * ((surplus F B M L).length + 1) := by
  apply Nat.lt_of_not_ge;intro ge
  have full : (tickets (surplus F B M L)).length ≤ (altered F B M).length := by
    rw [Nat.mul_succ] at ge
    have eq := edgeLength (surplus F B M L)
    rw [tickets,List.length_append,List.length_map,List.length_map]
    omega
  obtain ⟨D,sub,k,u,v,l⟩ := saturatedClique p.valid w basis n full
  exact noClique p w sub k u v l

/-- The upper bound on changed equations is strict for every nonempty
    set of mixed carriers, independent of the number of other shared gates. -/
theorem strictNullityPrice (p : Trim.Timely F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (pos : 0 < (carriers F B M).length) :
    2 * (altered F B M).length < ((carriers F B M).length - I.length) *
      ((carriers F B M).length - I.length + 1) := by
  have a := nullity p w nd s pos
  obtain ⟨L,b,t⟩ := exteriorBasis p.valid nd s
  by_cases n : 2 ≤ (surplus F B M L).length
  · exact Nat.lt_of_lt_of_le (strictSurplus p w b n)
      (Nat.mul_le_mul (by omega) (by omega))
  have z := alteredQuadratic p.valid w b
  have h := Nat.mul_le_mul (show (surplus F B M L).length ≤ 1 by omega)
    (show (surplus F B M L).length + 1 ≤ 2 by omega)
  have k := Nat.mul_le_mul (show 2 ≤ (carriers F B M).length - I.length by omega)
    (show 3 ≤ (carriers F B M).length - I.length + 1 by omega)
  omega

/-- Two or more erased gates require nullity at least three. -/
theorem threeIfTwo (p : Trim.Timely F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (two : 2 ≤ (erased F B M).length) :
    I.length + 3 ≤ (carriers F B M).length := by
  apply Nat.le_of_not_gt
  intro h
  have z := oneErasure p w r n bad nd s (by omega)
  omega

end Spill
#print axioms Spill.strictNullityPrice
#print axioms Spill.threeIfTwo
end
end MC.Cut.Strip.Fold.Triad.Core
