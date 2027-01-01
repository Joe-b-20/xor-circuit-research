import JointForce
import ThreeCertificate
import SquareBoundary
import FiveMixed

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

/-- At the visible floor there must be at least five genuinely mixed
helpers and at least four quiet auxiliaries in the submitted circuit. -/
theorem floorFive (ok : Computes F) (h : Exterior.visible F ≤ 45) :
    5 ≤ (TwoGap.M F 0 3).length ∧ 4 ≤ (F.filter TwoHoles.aux2).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,a,b,_,s⟩ := assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have p : Valid G := ⟨a,b⟩
  have mono : Exterior.visible G ≤ Exterior.visible F := (s.filter _).length_le
  obtain ⟨i,j,k,_⟩ := atFloor p (Nat.le_trans mono h)
  have m : (TwoGap.M G 0 3).length ≤ (TwoGap.M F 0 3).length := (s.filter _).length_le
  have := TwoGap.Shear.fiveMixed p (by omega) (by omega)
  refine ⟨by omega,?_⟩
  have z : (TwoHoles.exits2 G).length = 0 := by
    apply Nat.eq_zero_of_not_pos;intro l
    obtain ⟨g,t⟩ := List.exists_mem_of_length_pos l
    have := fifteen p.ok (TwoHoles.columnTwoRank p t List.mem_cons_self)
    omega
  have := TwoHoles.fourAux p
  have := (s.filter TwoHoles.aux2).length_le
  omega

def tightRoutes (F : List Gate) :=
  (Three.Trace F ∧ Three.PairCounts F) ∨
    (Straight.Boundary F ∧ (¬PortalFour.UsesSeven F →
      ∃ r s k i t u v w X Y Z W, [r,s,k,i].Nodup ∧ Fold.Band F r t X ∧ Fold.Band F s u Y ∧
        Fold.Band F k v Z ∧ Fold.Band F i w W ∧ Three95.Four X Y Z W ∧ Straight.ThreeStripes t u v w))

theorem routesTight (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    tightRoutes F := by
  rcases Three.split96 ok l r with t|⟨n,_,_⟩
  · exact .inl t
  rcases Straight.route96 ok l r with t|t
  · have := t.1;omega
  exact .inr ⟨t,fun o => t.1.atLeastThree o (by omega)⟩

theorem real76External (ok : Computes F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    RealBoundary F :=
  real76 (MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩) l cl

theorem real023 (ok : Computes F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) :
    RealBoundary F := by
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  exact real76External ok l (cleanOf F (by decide : [5,6,7] ⊆ positions) sub (by decide))

theorem unrestrictedCrossing (ok : Computes F) :
    76 ≤ F.length ∧ 16 ≤ effective F + (F.filter Seventh.incoming).length +
      (F.filter TwoHoles.aux2).length ∧ 47 ≤ Exterior.visible F + (F.filter TwoHoles.aux2).length ∧
    ((F.filter Triple.helper).length ≤ 10 → 49 ≤ Exterior.visible F + (F.filter TwoHoles.aux2).length) ∧
    ((F.filter Seventh.incoming).length + (F.filter TwoHoles.aux2).length ≤ 17 →
      disagreement F ∧ 1 ≤ effective F) ∧
    (F.length ≤ 76 → (routedCost F = 96 → tightRoutes F) ∧
      (Clean F [5,6,7] → RealBoundary F)) := by
  obtain ⟨a,b⟩ := jointUnrestricted ok
  exact ⟨MC.unrestricted76 ok,jointEffective ok,a,b,Exterior.crossing ok,fun l =>
    ⟨routesTight ok l,real76External ok l⟩⟩

structure CrossingObstruction (F : List Gate) : Prop extends ForestObstruction F where
  reduced : 16 ≤ effective F + (F.filter Seventh.incoming).length + (F.filter TwoHoles.aux2).length
  interior : over F + 45 + Exterior.cost (Exterior.captured F Exterior.localRows).length ≤ Exterior.visible F
  quiet : 47 ≤ Exterior.visible F + (F.filter TwoHoles.aux2).length
  ten : (F.filter Triple.helper).length ≤ 10 → 49 ≤ Exterior.visible F + (F.filter TwoHoles.aux2).length
  mix : Exterior.visible F ≤ 45 → 5 ≤ (TwoGap.M F 0 3).length ∧ 4 ≤ (F.filter TwoHoles.aux2).length
  roots : (F.filter Seventh.incoming).length + (F.filter TwoHoles.aux2).length ≤ 17 →
    disagreement F ∧ 1 ≤ effective F
  reroute : F.length ≤ 76 → routedCost F = 96 → tightRoutes F
  real : F.length ≤ 76 → Clean F [5,6,7] → RealBoundary F
  dense : F.length ≤ 76 → Clean F [5,6,7] → TwoHoles.quietAux F → Corrected F

theorem crossingCertificate (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ CrossingObstruction F := by
  obtain ⟨F,k,o⟩ := forestCertificate h l
  have p := o.selected.valid
  obtain ⟨_,j,a,b,c,d⟩ := unrestrictedCrossing p.ok
  exact ⟨F,k,o,j,(overPrice p.ok).1,a,b,floorFive p.ok,c,fun q => (d q).1,
    fun q => (d q).2,fun q => corrected76 p q⟩

/-- The right side remains open. -/
theorem optimalIffNoCrossing : MC.Optimal88 ↔ ¬∃ F, CrossingObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoForest.mp h ⟨F,p.toForestObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro l
  obtain ⟨F,_,p⟩ := crossingCertificate h (by omega)
  exact none ⟨F,p⟩
end
end MC.Cut.Strip.Fold.Triad.Core
