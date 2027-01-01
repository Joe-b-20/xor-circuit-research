import OnlyTwo96
import ExactShape
import SharpTen
import FiveShapes
import StrikeTotal
import TwinTen
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open Physical
open MC.Innovations (sums)
 
/-- The 88-gate upper witness takes a different sharing tradeoff. -/
theorem witnessMeasure : MC.witness.length = 88 ∧ (MC.witness.filter Triple.helper).length = 13 ∧
    (MC.witness.filter Triple.live).length = 29 := by native_decide


/-- No normalization or side assumptions are required of the input F. -/
theorem unrestrictedRoute96 (ok : Computes F) (l : F.length ≤ 76) :
    F.length = 76 ∧ 96 ≤ routedCost F ∧ 20 + Routes.absent F ≤ Routes.repeats F ∧
    (affected F = [0,2,3] → 2 ∈ branchBlocks F) := by
  have minF : Minimum F := ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have v := MinimumValid minF
  have z := TwoGap.all96 v l
  exact ⟨Nat.le_antisymm l (MC.unrestricted76 ok),z.1,z.2,
    fun h => TwoGap.anyRoute v l (by rw [h];decide) (by simp [h])⟩

structure ProjectionObstruction (F : List Gate) : Prop extends JointObstruction F where
  helperCount : 10 ≤ (F.filter Triple.helper).length
  liveCount : 26 ≤ (F.filter Triple.live).length
  pressureCount : 37 ≤ LastPressure.pressure F
  activeCount : 44 ≤ (F.filter (fun g => !Triple.quiet (val g))).length
  special : affected F ⊆ [0,3] → 81 ≤ F.length
  charge : F.length ≤ 76 → 96 ≤ routedCost F ∧ 20 ≤ Routes.repeats F ∧
    (affected F = [0,2,3] → 2 ∈ branchBlocks F)
  narrow : F.length ≤ 77 → routedCost F = 95 →
    F.length = 77 ∧ (branchBlocks F).length = 1 ∧ Saturated F ∧
    matchesSet (affected F) TwoGap.fiveSets ∧ (affected F = [0,2,3] → branchBlocks F = [2])
  aggregate : ∀ B M, Window B M → ∀ I : Word, (sums I).Nodup →
    I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M)) →
    let m := (Spill.carriers F B M).length
    Strike.demand F B M + 2 * (altered F B M).length + (Spill.triples F B M).length ≤
      m * (m - I.length + (Strike.purePorts F B M).length)

theorem projectionCertificate (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ ProjectionObstruction F := by
  obtain ⟨F,k,o⟩ := jointCertificate h l
  have p := o.selected.valid
  obtain ⟨a,b,c,d⟩ := TwoGap.allPrograms p.ok
  refine ⟨F,k,o,a,b,c,d,?_,?_,?_,fun _ _ w _ => Strike.total o.selected w⟩
  · intro t;have := TwoGap.special81 p t;omega
  · intro t
    obtain ⟨_,u,v,w⟩ := unrestrictedRoute96 p.ok t
    exact ⟨u,by omega,w⟩
  intro t q
  refine ⟨?_,TwoGap.narrowFive p t q⟩
  have a : 76 < F.length := Nat.lt_of_not_le (fun z => TwoGap.no95 o.selected z q)
  omega

/-- Excluding the remaining witnesses is open. -/
theorem optimalIffNoProjection : MC.Optimal88 ↔ ¬∃ F, ProjectionObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoJoint.mp h ⟨F,p.toJointObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,_,p⟩ := projectionCertificate h (by omega)
  exact none ⟨F,p⟩
end
end MC.Cut.Strip.Fold.Triad.Core
