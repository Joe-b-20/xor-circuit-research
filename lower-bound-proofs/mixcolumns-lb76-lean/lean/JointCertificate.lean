import FamilyImages
import ReaderPrice
import NestedFour
import OpposingBands
import Only023
import CompleteCuts
import StrictNullity
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open MC.Innovations (sums)
open Physical

/-- Necessary conditions on one globally shortest counterexample. The auxiliary
    programs may be chosen separately for each cover of the target outputs. -/
structure JointObstruction (F : List Gate) : Prop extends CutObstruction F where
  joint : ∀ B M N, Window B M → Window (complement B) N → ∀ I : Word, (sums I).Nodup →
    I ⊆ sums ((Parallel.support F B M N).map (Parallel.joint M N)) →
    let d := (Parallel.support F B M N).length - I.length
    Parallel.D F B M N ≤ Parallel.V F B M N ∧
    I.length + Parallel.V F B M N ≤ (Parallel.support F B M N).length ∧
    2 * Parallel.changed F B M N ≤ d * (d+1) ∧
    ((Parallel.leaks F B M ∨ Parallel.leaks F (complement B) N) →
      Parallel.D F B M N < Parallel.changed F B M N)
  strictPrice : ∀ B M, Window B M → ∀ I : Word, (sums I).Nodup →
    I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M)) →
    0 < (Spill.carriers F B M).length →
    2 * (altered F B M).length < ((Spill.carriers F B M).length - I.length) *
      ((Spill.carriers F B M).length - I.length + 1)
  boundary : F.length ≤ 76 → routedCost F = 95 →
    affected F = [0,2,3] ∧ (F.filter Triple.helper).length ≤ 9 ∧
    ((∃ X, TwoGap.Locked F 0 3 X) ∨ (∃ Y, TwoGap.Locked F 3 0 Y))
  families : ∀ T τ, Portfolio.Cover T τ →
    ∃ U, Portfolio.Optimal T τ U ∧ (Portfolio.pool T U).length = F.length

theorem jointCertificate (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ JointObstruction F := by
  obtain ⟨F,n,p⟩ := allCuts h l
  refine ⟨F,n,p,?_,fun _ _ w _ => Spill.strictNullityPrice p.order w,?_,?_⟩
  · intro B M N w z I nd s
    have t := Parallel.bounds p.selected w z nd s
    exact ⟨t.1,t.2.1,t.2.2.1,fun d => (t.2.2.2 d).1⟩
  · exact fun u c => ⟨Physical.only023 p.selected u c,TwoGap.globalNine p.selected u c,
      TwoGap.forced95 p.selected u c⟩
  exact fun _ _ c => Portfolio.forMinimum p.selected c

/-- The negated existence statement on the right remains open. -/
theorem optimalIffNoJoint : MC.Optimal88 ↔ ¬∃ F, JointObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoCuts.mp h ⟨F,p.toCutObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,_,p⟩ := jointCertificate h (by omega)
  exact none ⟨F,p⟩
end
end MC.Cut.Strip.Fold.Triad.Core
