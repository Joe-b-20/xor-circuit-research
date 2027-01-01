import PriceThirtyThree
import QuietDouble
import ProfileConsequences
import QuietSix
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x : Mask}

open TwoHoles (aux2)
open TwoGap (M lowKey)

/-- The two lower bounds count different objects. The repeated projected
values are charged in addition to the 33 necessary new values. -/
theorem unrestrictedPrices (ok : Computes F) :
    over F + 33 ≤ (F.filter charged).length ∧
    over F + 47 ≤ visible F ∧ 50 ≤ visible F + (F.filter aux2).length := by
  exact ⟨overCost33 ok,by have := (overPrice47 ok).1;omega,joint50 ok⟩

theorem liveAt33 (ok : Computes F) (k : (F.filter charged).length ≤ over F + 33) :
    13 ≤ (F.filter Triple.helper).length ∧ 29 ≤ (F.filter Triple.live).length := by
  have n := (ExactCharge.thirteen ok (by omega)).1
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have := Triple.sixteen (show Valid H from ⟨h,c⟩)
  have := (s.filter Triple.terminal).length_le
  have := Triple.extraCost F
  exact ⟨n,by omega⟩

def Alternative (F : List Gate) : Prop :=
  ¬TwoLabels F ∨ evenActive F ∨ (F.filter Triple.helper).length ≤ 12 ∨
    (F.filter Triple.live).length ≤ 28 ∨ QuietRoutes.Plan88 F ∨
    ∃ x ∈ wires F, ¬act x ∧ nib 7 x ≠ 0 ∧ TwoGap.Shear.odd x = false

/-- Any listed obstruction rules out equality simultaneously for three
different accounts, without a bound on the physical length. -/
theorem priceStep (ok : Computes F) (k : Alternative F) :
    over F + 34 ≤ (F.filter charged).length ∧ over F + 48 ≤ visible F ∧
    51 ≤ visible F + (F.filter aux2).length := by
  have n : over F + 34 ≤ (F.filter charged).length := by
    apply Nat.le_of_not_gt;intro l
    have := liveAt33 ok (by omega)
    rcases k with a|a|a|a|a|⟨x,m,b,c,e⟩
    · exact a (twoLabelsAt33 ok (by omega))
    · have := evenSubmitted ok a;omega
    · omega
    · omega
    · have := (plan34 ok a).1;omega
    have := anyEven34 ok m b c e;omega
  have := (table ok).1
  have := visiblePartition F
  refine ⟨n,by omega,?_⟩
  apply Nat.le_of_not_gt; intro t
  have := (floorFifty ok (by omega)).charge
  omega

theorem branchPrice33 (ok : Computes F) (l : F.length ≤ 76)
    (k : (F.filter charged).length ≤ over F + 33 ∨ 2 ∉ branchBlocks F ∨
      4 ∉ boundary F ∨ QuietRoutes.profile F ∉ QuietRoutes.profiles11) :
    (∀ P : Bundle.Plan, P.root = F → Bundle.Valid P → 89 ≤ Bundle.totalCost P) ∧
    89 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have no : ¬QuietRoutes.Plan88 F := by
    intro e
    have t := QuietRoutes.tightPlan ok l e
    rcases k with r|r|r|r
    · have := t.charge;omega
    · exact r t.branch
    · exact r t.boundary4
    exact r (QuietRoutes.planEleven ok l e)
  constructor
  · intro P h v
    have := Bundle.cost88 v
    have n : Bundle.totalCost P ≠ 88 := fun e => no ⟨P,h,v,e⟩
    omega
  have := Trail.pressure p
  have u : routedCost F ≠ 88 + 2*(affected F).length + (branchBlocks F).length :=
    fun e => no (QuietRoutes.planOfSat (equalityCase p e))
  omega

structure KeyCandidate (F : List Gate) : Prop extends Core.SeparationCandidate F where
  newCharge : over F + 33 ≤ (F.filter charged).length
  visibleTotal : over F + 47 ≤ visible F
  jointTotal : 50 ≤ visible F + (F.filter aux2).length
  strict : Alternative F → over F + 34 ≤ (F.filter charged).length ∧
    over F + 48 ≤ visible F ∧ 51 ≤ visible F + (F.filter aux2).length
  minimalKeys : (F.filter charged).length ≤ over F + 33 →
    TwoLabels F ∧ HighReleases F ∧
    ∃ U : List (Nib × Nib), (M F 0 3).map (fun g => lowKey (val g)) ⊆ U ∧ U.length ≤ 8
  subtotal50 : visible F + (F.filter aux2).length ≤ 50 → FloorFifty F
  quiet56 : F.length ≤ 76 → Clean F [5,6] →
    FloorFifty F ∧ 2 ∈ branchBlocks F ∧ 7 ∈ branchBlocks F ∧
      Joint.paid F 7 = 0 ∧ ¬QuietRoutes.Plan88 F
  planRestrictions : F.length ≤ 76 → QuietRoutes.Plan88 F →
    QuietRoutes.TightPlan F ∧ QuietRoutes.profile F ∈ QuietRoutes.profiles11

theorem submittedKeys (ok : Computes F) (l : F.length ≤ 87) : KeyCandidate F := by
  obtain ⟨c,v,j⟩ := unrestrictedPrices ok
  exact ⟨Core.submittedCandidate ok l,c,v,j,priceStep ok,
    fun k => ⟨twoLabelsAt33 ok (by omega),releases33 ok (by omega),mixedLowEight ok (by omega)⟩,
    floorFifty ok,twoBranches ok,fun z p => ⟨QuietRoutes.tightPlan ok z p,QuietRoutes.planEleven ok z p⟩⟩

/-- The remaining issue is whether any KeyCandidate exists. -/
theorem keyGoal : MC.Optimal88 ↔ ¬∃ F, KeyCandidate F := by
  constructor
  · rintro ⟨_,lower⟩ ⟨F,c⟩
    have := lower F c.ok
    have := c.small
    omega
  intro none
  refine ⟨MC.upper88,?_⟩
  intro F ok
  exact Nat.le_of_not_gt (fun h => none ⟨F,submittedKeys ok (by omega)⟩)
end
end MC.Cut.Strip.Fold.Triad.Exterior

