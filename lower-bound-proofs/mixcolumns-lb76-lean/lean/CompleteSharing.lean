import Eight
import OneGain
import MixedViews
import MultiExcess
import LightSpan95
import FanFrontier
import AtRoot
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open Physical

/-- At the 95 boundary the per-block guaranteed charges add up exactly.
    This gives density four for both the shortest length and the straight case. -/
theorem paidGroup (p : Least F) (l : F.length ≤ 77) (c : routedCost F = 95)
    (n : F.length = 76 ∨ (branchBlocks F).length = 0) :
    ∃ B, Dense F (guaranteed F) 4 B ∧
      (∀ r ∈ affected F, B r →
         guaranteed F r + 4 + (if 1 < countBad F B then 1 else 0) ≤ returned F B r) ∧
      (∀ C, 0 < countBad F (side B C) → 0 < countBad F (side B (complement C)) →
        2 ≤ (F.filter (across F B C)).length) := by
  have u := (edge95 p.valid l c).1
  have y := Trail.pressure p.valid
  have z := priceSum F
  let t := 95 - (blocks.map (guaranteed F)).sum
  have a : routedCost F = t + (blocks.map (guaranteed F)).sum := by unfold t;omega
  obtain ⟨B,v⟩ := locate p (by omega) a 4 (by unfold t;omega)
  refine ⟨B,v,fun r m b => ?_,fun C x y => ?_⟩
  · have := contribution p.valid v m b;omega
  have := twoShared p.valid v x y;omega

/-- These inequalities hold simultaneously for every minimum circuit. -/
structure Necessary (F : List Gate) : Prop where
  shortest : Minimum F
  prior : Obstruction95 F
  residualBound : ∀ B L, complete F B L → alone F B ≤ cost F B L
  attained : ∀ B, complete F B (remnant F B) ∧ cost F B (remnant F B) = alone F B
  views : ∀ B f, LegalViews F B f → alone F B ≤ cost F B (basket B (viewed F f))
  copies : ∀ B f, LegalViews F B f →
    alone F B ≤ (distinctNew [] (F.flatMap (freshCopies F B f))).length
  source : ∀ B x W, port F B x →
    (∀ y, port F B y → y ≠ x → y ∈ Innovations.sums W) →
    (∀ y, target B y → y ∈ Innovations.sums W) → x ∈ Innovations.sums W
  pressure : F.length ≤ 77 → 95 ≤ routedCost F ∧ 18 + Routes.absent F ≤ Routes.repeats F
  edge : F.length ≤ 77 → routedCost F = 95 → Edge95 F
  sets : F.length ≤ 76 → routedCost F = 95 → matchesSet (affected F) eightSets

theorem necessary (m : Minimum F) (l : F.length ≤ 87) : Necessary F := by
  have p := MinimumValid m
  exact ⟨m,atMinimum95 m l,fun _ _ => residual m,residualExact m,linearCut m,copyUnion m,
    fun _ _ _ => sourceSpan m,Drop.charge95all p,edge95 p,fun a c =>
    narrowPaid p (by omega) (at95 p a c).1 (at95 p a c).2.2.2.2.1⟩

/-- The strict bound is on the raw payment for separate offers.
    The residual program is allowed full reuse and has the weak bound. -/
structure SharingObstruction (F : List Gate) : Prop extends Necessary F where
  selected : Least F
  used : Routes.absent F = 0
  strict : ∀ B D, Offers F B D → coupled F B → alone F B < bill B D
  locality : ∀ B M, Window B M → bridges F B ≤ 1 →
    ∀ x, reaches F B x → x ∉ stage F → x &&& M = x
  singleton : ∀ r ∈ affected F, r ∈ [2,5,6,7] → ∀ n, CanSave F r n →
      n + 1 ≤ bridges F (singleBlock r)
  connected : F.length = 87 → ∀ P : Bundle.Plan, Bundle.Valid P → P.root = F →
    Bundle.totalCost P = 88 → ConnectedSharing F
  prices : ∃ (d : Rate) (P : Bundle.Plan), (∀ r, ExactSaving F r (d r)) ∧
    P.root = F ∧ Bundle.Valid P ∧ routedCost F = Bundle.totalCost P + (blocks.map d).sum ∧
    (∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P)) ∧
    (∀ C, F.length + forced F C ≤ Bundle.totalCost P + regional C d ∧
      (coupled F (complement C) → F.length + forced F C < Bundle.totalCost P + regional C d)) ∧
    ∀ k, F.length + k * (affected F).length ≤ Bundle.totalCost P → ∃ B, Dense F d k B

theorem globalSharing (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ SharingObstruction F := by
  obtain ⟨F,p,n⟩ := minimum h
  exact ⟨F,n,necessary ⟨p.valid.ok,p.shortest⟩ (by omega),p,allUsed p,fun _ _ => strictCost p,
    fun _ _ w k _ => oneCone p w k,fun _ m s => singletonPrice p m s,
    fun u _ => connected87 p u,lightRule p (by omega)⟩

/-- The two secondary objectives may pick different minima. The structural
    and transpose constraints on U all hold on the same U. -/
theorem pairedSharing (h : Computes G) (l : G.length ≤ 87) :
    ∃ F U T e a, F.length ≤ G.length ∧ U.length = F.length ∧ T.length = F.length ∧
      SharingObstruction F ∧ Necessary U ∧ MC.Reverse.Four.Combined U T e a := by
  obtain ⟨F,n,p⟩ := globalSharing h l
  obtain ⟨U,T,e,a,q,t⟩ := MC.Reverse.Four.selected h
  have m : Minimum U := ⟨q.computes,fun H k => q.stable.minimum false H (asRun k)⟩
  have r := p.shortest.2 _ m.1
  have s := m.2 _ p.shortest.1
  have := q.stable.sameLength
  exact ⟨F,U,T,e,a,n,by omega,by omega,p,necessary m (by omega),q⟩

/-- The nonexistence statement on the right remains open. -/
theorem optimalIffNoSharing : MC.Optimal88 ↔ ¬∃ F, SharingObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoObstruction95.mp h ⟨F,p.prior⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro l
  obtain ⟨F,_,p⟩ := globalSharing h (by omega)
  exact none ⟨F,p⟩

#print axioms paidGroup
#print axioms pairedSharing
#print axioms optimalIffNoSharing
end
end MC.Cut.Strip.Fold.Triad.Core
