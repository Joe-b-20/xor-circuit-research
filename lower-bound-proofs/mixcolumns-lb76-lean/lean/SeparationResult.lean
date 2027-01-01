import LocalSeven
import SeparationCertificate
import OneMixedPrice
import Seven34
import JointForty
import HighRelease
import SparseMixed
import ProjectionCertificate
import ShiftCertificate
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
open TwoHoles (aux2)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

/-- Even a single mixed wire in the submitted circuit costs an extra
    projected helper. Only zero and duplicate values are discarded. -/
theorem submittedMixed (ok : Computes F)
    (m : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0) :
    11 ≤ (F.filter Triple.helper).length ∧ 27 ≤ (F.filter Triple.live).length := by
  have r : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,w,f,_,s,k⟩ := discardZero r
  have keep {x : Mask} (m : x ∈ wires F) (n : x ≠ 0) : x ∈ wires G :=
    k _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem _))) n
  have p : Valid G := ⟨⟨w,fun x h => keep (ok.2 _ h)
    (fun e => (show (0 : Mask) ∉ outputs by native_decide) (e ▸ h))⟩,f⟩
  obtain ⟨x,a,b,c⟩ := m
  have u : x ∈ wires G := keep a (fun e => b (by rw [e];rfl))
  have h : 11 ≤ (G.filter Triple.helper).length := by
    apply Nat.le_of_not_gt;intro t
    have y := helperSeparated p (by omega)
    exact c (TwoGap.Shear.isolatedOf p (.inl ⟨rfl,rfl⟩) y x u b)
  have := Triple.sixteen p
  have := Triple.extraCost G
  exact ⟨Nat.le_trans h (s.filter _).length_le,Nat.le_trans (by omega) (s.filter _).length_le⟩

/-- Equality in the charged floor forces a compact projection carrying
    twelve helpers, with both low stripes present at least twice. -/
theorem chargedEndpoint (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F) :
    ¬evenActive F ∧ 12 ≤ (F.filter Triple.helper).length ∧
    ∃ G, Valid G ∧ (G.filter charged).length = 32 ∧
      (G.filter Triple.helper).length = 12 ∧ (G.filter Seventh.highOnly).length = 4 ∧
      2 ≤ (TwoGap.M G 0 3).length := by
  obtain ⟨G,p,r,t⟩ := overWitness ok
  have c := charge32 p
  obtain ⟨a,b⟩ := only32 p (by omega)
  exact ⟨fun e => by have := evenSubmitted ok e;omega,by omega,G,p,by omega,a,b,
    TwoGap.Shear.twoMixedAt32 p (by omega)⟩

/-- An auxiliary plan with the smallest possible cost must pay on
    stripe 7. The floor of the distinct-key count excludes that payment. -/
theorem planCharge (ok : Computes F) (s : QuietRoutes.Plan88 F) :
    33 + over F ≤ (F.filter charged).length ∧
    50 ≤ Exterior.visible F + (F.filter aux2).length := by
  obtain ⟨P,rfl,t,e⟩ := s
  have p : Valid P.root := ⟨ok,t.fr⟩
  have n := (Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.1
  obtain ⟨x,m,y,i,z,j,rfl,ne,a⟩ := Seventh.initialHigh p n
  have test : inputs.all (fun y => inputs.all (fun z => decide (y ≠ z →
      (y ^^^ z) &&& stripe 7 = y ^^^ z →
      ¬Triple.act (y ^^^ z) ∧ nib 7 (y ^^^ z) ≠ 0 ∧ TwoGap.Shear.odd (y ^^^ z) = false))) :=
    by native_decide
  obtain ⟨d,u,f⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ i) _ j) ne a
  have h := anyEven33 ok m d u f
  refine ⟨h,?_⟩
  apply Nat.le_of_not_gt;intro low
  have := (floor49Any ok (by omega)).1
  omega

theorem cheapestKeys (ok : Computes F) (l : (F.filter charged).length ≤ 32 + over F) :
    HighReleases F ∧
    (∀ P : Bundle.Plan, P.root = F → Bundle.Valid P → 89 ≤ Bundle.totalCost P) ∧
    (F.length ≤ 76 → 7 ∈ branchBlocks F) := by
  refine ⟨highReleases ok l,?_,fun b => highBranch
    (MinimumValid ⟨ok,fun _ w => Nat.le_trans b (MC.unrestricted76 w)⟩) l⟩
  intro P r v
  have := Bundle.cost88 v
  apply Nat.le_of_not_gt;intro low
  have := (planCharge ok ⟨P,r,v,by omega⟩).1
  omega

/-- Every submitted circuit at the present lower endpoint must incur
  at least 21 more repetitions than omissions across the routes. -/
theorem routed97 (ok : Computes F) (l : F.length ≤ 76) :
    F.length = 76 ∧ 97 ≤ routedCost F ∧ 21 + Routes.absent F ≤ Routes.repeats F := by
  have low := unrestrictedRoute96 ok l
  have neq : routedCost F ≠ 96 := by
    intro r
    obtain ⟨_,b,s⟩ := QuietRoutes.fourAt96 ok l r
    have z := QuietRoutes.planBranch ok l (QuietRoutes.planOfSat s)
    rw [List.eq_nil_of_length_eq_zero b] at z
    simp at z
  have := Routes.balance F
  exact ⟨low.1,by omega,by omega⟩

theorem through96 (ok : Computes F) (r : routedCost F ≤ 96) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro h
  have := (routed97 ok (by omega)).2.1
  omega

theorem net20 (ok : Computes F) (r : Routes.repeats F ≤ 20 + Routes.absent F) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro h
  have := (routed97 ok (by omega)).2.2
  omega

/-- A conjunction of necessary conditions in the original unrestricted
    model. The submitted computation itself must satisfy them. -/
structure SeparationCandidate (F : List Gate) : Prop where
  ok : Computes F
  small : F.length ≤ 87
  lower : 76 ≤ F.length
  mixed : (∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0) →
    11 ≤ (F.filter Triple.helper).length ∧ 27 ≤ (F.filter Triple.live).length
  baseCharge : 32 + over F ≤ (F.filter charged).length
  parity : evenActive F →
    over F + 34 ≤ (F.filter charged).length ∧
    over F + 48 + Exterior.cost (Exterior.captured F localRows).length ≤ Exterior.visible F ∧
    51 ≤ Exterior.visible F + (F.filter aux2).length
  smallSum : Exterior.visible F + (F.filter aux2).length ≤ 50 →
    ¬evenActive F ∧ 12 ≤ (F.filter Triple.helper).length ∧ 28 ≤ (F.filter Triple.live).length
  few : (F.filter Triple.helper).length ≤ 11 → over F + 34 ≤ (F.filter charged).length
  floor : (F.filter charged).length ≤ 32 + over F →
    ¬evenActive F ∧ 12 ≤ (F.filter Triple.helper).length ∧
    ∃ G, Valid G ∧ (G.filter charged).length = 32 ∧ (G.filter Triple.helper).length = 12 ∧
      (G.filter Seventh.highOnly).length = 4 ∧ 2 ≤ (TwoGap.M G 0 3).length
  clean : Clean F [5,6,7] ∨ Clean F [2,5] ∨ Clean F [2,6] → 77 ≤ F.length
  routes : F.length ≤ 76 →
    (2 ∈ affected F ∨ 5 ∈ affected F ∧ 6 ∈ affected F) ∧
    (5 ∈ affected F ∨ 6 ∈ affected F ∨ 7 ∈ affected F) ∧
    (Clean F [5,6] → 2 ∈ branchBlocks F)
  routing : F.length ≤ 76 →
    F.length = 76 ∧ 97 ≤ routedCost F ∧ 21 + Routes.absent F ≤ Routes.repeats F
  sparse : (F.filter charged).length ≤ 32 + over F →
    ∃ x ∈ ((TwoGap.M F 0 3).map val).map Exterior.key,
    ∃ y ∈ ((TwoGap.M F 0 3).map val).map Exterior.key, x ≠ y
  subtotal : Exterior.visible F + (F.filter aux2).length ≤ 49 →
    (F.filter charged).length = 32 + over F ∧ HighReleases F
  cheapest : (F.filter charged).length ≤ 32 + over F →
    HighReleases F ∧
    (∀ P : Bundle.Plan, P.root = F → Bundle.Valid P → 89 ≤ Bundle.totalCost P) ∧
    (F.length ≤ 76 → 7 ∈ branchBlocks F)
  stage : Zones.feeds (MC.Cut.book 7 (stage F)) → 34 + over F ≤ (F.filter charged).length
  plan : F.length ≤ 76 → QuietRoutes.Plan88 F → 2 ∈ branchBlocks F ∨ 6 ∈ branchBlocks F
  unbranched : F.length ≤ 76 → 2 ∉ branchBlocks F → 6 ∉ branchBlocks F →
    (∀ P : Bundle.Plan, P.root = F → Bundle.Valid P → 89 ≤ Bundle.totalCost P) ∧
    89 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F
  clean7 : F.length ≤ 76 → Clean F [7] → 34 + over F ≤ (F.filter charged).length

theorem submittedCandidate (ok : Computes F) (small : F.length ≤ 87) : SeparationCandidate F :=
  ⟨ok,small,MC.unrestricted76 ok,submittedMixed ok,by have := overCost32 ok;omega,even51 ok,smallSubtotal ok,elevenSubmitted ok,
   chargedEndpoint ok,clean77Submitted ok,at76 ok,routed97 ok,
   fun h => ((overSparse ok).resolve_left (by omega)).2.2,
   floor49Any ok,cheapestKeys ok,feedAny ok,QuietRoutes.planBranch ok,QuietRoutes.unbranched89 ok,
   fun l => cleanSeven34 (MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩)⟩

/-- The outstanding condition is emptiness of SeparationCandidate. -/
theorem separationGoal : MC.Optimal88 ↔ ¬∃ F, SeparationCandidate F := by
  constructor
  · rintro ⟨_,lower⟩ ⟨F,c⟩
    have := lower F c.ok
    have := c.small
    omega
  intro none
  refine ⟨MC.upper88,?_⟩
  intro F ok
  exact Nat.le_of_not_gt (fun h => none ⟨F,submittedCandidate ok (by omega)⟩)

end
end MC.Cut.Strip.Fold.Triad.Core
