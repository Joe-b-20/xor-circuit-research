import RouteFork
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open Exterior

/-- The smallest visible count in our lower bound would force actual mixing
between stripes 0 and 3. Counts apply to the original gate list. -/
theorem boundary45 (ok : Computes F) (l : Exterior.visible F ≤ 45) :
    Exterior.visible F = 45 ∧ (F.filter Seventh.incoming).length = 14 ∧
    (F.filter Triple.helper).length = 11 ∧ 4 ≤ (TwoGap.M F 0 3).length ∧
    (Exterior.captured F Exterior.localRows).length = 0 ∧ 12 ≤ (F.filter (Exterior.hard Exterior.localRows)).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨h,c⟩
  have mono (f : Gate → Bool) : (G.filter f).length ≤ (F.filter f).length :=
    (s.filter f).length_le
  have m : Exterior.visible G ≤ Exterior.visible F := mono _
  obtain ⟨i,j,k,t,_,_⟩ := Exterior.atFloor v (Nat.le_trans m l)
  have mix : (TwoGap.M G 0 3).length ≤ (TwoGap.M F 0 3).length := mono _
  have a := mono Triple.helper
  have b := mono Seventh.incoming
  have d := mono Seventh.highOnly
  have w := mono Triple.terminal
  have y := Triple.sixteen v
  have p := Triple.extraCost F
  have z := (Exterior.price ok).1
  have q : (Exterior.captured F Exterior.localRows).length = 0 := by
    unfold Exterior.cost at z
    split at z
    · assumption
    repeat' first | omega | split at z
  have := (Exterior.hardRows ok).1
  have := Seventh.counts F
  unfold Exterior.visible at l z ⊢
  exact ⟨by omega,by omega,by omega,by omega,q,by omega⟩

/-- All assumptions about the external program appear explicitly here. -/
theorem unrestrictedForest (ok : Computes F) :
    76 ≤ F.length ∧ 45 ≤ Exterior.visible F ∧
    ((F.filter Triple.helper).length ≤ 10 → 47 ≤ Exterior.visible F) ∧
    (F.length ≤ 76 → 96 ≤ routedCost F ∧
      (affected F = [0,2,3] → 97 ≤ routedCost F ∧ Exterior.charge12 F ≤ 1)) := by
  obtain ⟨a,b⟩ := TwoGap.Shear.allVisible ok
  refine ⟨MC.unrestricted76 ok,a,b,fun l => ?_⟩
  refine ⟨(unrestrictedRoute96 ok l).2.1,fun s => ?_⟩
  obtain ⟨i,_,j,_⟩ := Exterior.at76 ok l s
  exact ⟨i,j⟩

structure ForestObstruction (F : List Gate) : Prop extends ProjectionObstruction F where
  active45 : 45 ≤ Exterior.visible F
  exact10 : (F.filter Triple.helper).length ≤ 10 → 47 ≤ Exterior.visible F
  entryPrice : 45 + Exterior.cost (Exterior.captured F Exterior.localRows).length ≤ Exterior.visible F
  lastEight : 45 + Exterior.shortCost (Exterior.captured F Exterior.shortRows).length +
      (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ Exterior.visible F
  forced : 12 ≤ (Exterior.captured F Exterior.localRows).length + (F.filter (Exterior.hard Exterior.localRows)).length
  noTail : F.length ≤ 77 → ¬affected F ⊆ [0,3,5] ∧ ¬affected F ⊆ [0,3,6] ∧ ¬affected F ⊆ [0,3,7]
  paths : F.length ≤ 76 → affected F = [0,2,3] →
    97 ≤ routedCost F ∧ Exterior.charge12 F ≤ 1 ∧ (TwoHoles.ordinarySpare F → TwoHoles.full F ≤ 1) ∧
    ∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → 90 ≤ Bundle.totalCost Q
  loose : F.length ≤ 76 → (affected F).length = 3 → ¬ Saturated F

theorem forestCertificate (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ ForestObstruction F := by
  obtain ⟨F,k,o⟩ := projectionCertificate h l
  have p := o.selected.valid
  obtain ⟨a,b⟩ := TwoGap.Shear.allVisible p.ok
  obtain ⟨u,v,_⟩ := Exterior.price p.ok
  refine ⟨F,k,o,a,b,u,v,(Exterior.hardRows p.ok).1,TwoGap.noThreeTails p,?_,noThreeSaturated p⟩
  intro n s
  obtain ⟨i,_,j,_,w⟩ := Exterior.at76 p.ok n s
  exact ⟨i,j,fun sp => (TwoHoles.ordinaryLimit p n (by rw [s];decide) sp).1,w⟩

/-- This is a reduction. Nonexistence of these obstructions is open. -/
theorem optimalIffNoForest : MC.Optimal88 ↔ ¬∃ F, ForestObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoProjection.mp h ⟨F,p.toProjectionObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,_,p⟩ := forestCertificate h (by omega)
  exact none ⟨F,p⟩
end
end MC.Cut.Strip.Fold.Triad.Core
