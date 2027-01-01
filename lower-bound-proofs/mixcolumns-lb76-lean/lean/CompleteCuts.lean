import NullityPrice
import DoubleRank
import JointDebt
import CompleteSharing
import PureLimit
import RankPrice
import EntryEquality
import NoSaturation
import ObstructSpan
import SpillLine
import DecodeCost
import TagSlots
import LastBound
import ActualTails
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

/-- One choice of circuit supports every cut at once, even when different
    groups use different input masks. The size cap comes from Obstruction95. -/
structure CutObstruction (F : List Gate) : Prop extends SharingObstruction F where
  order : Trim.Timely F
  stageClosed : ∀ x ∈ stage F, ∀ y ∈ stage F, Pure (x ^^^ y) → x ^^^ y ∈ wires F → x ^^^ y ∈ stage F
  pairRank : ∀ B M, Window B M → ∀ I : Word, (sums I).Nodup →
    I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M)) →
    (erased F B M).length + I.length ≤ (Spill.carriers F B M).length
  doubleRank : ∀ B M, Window B M → ∀ I : Word, (sums I).Nodup →
    I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M)) →
    0 < (Spill.carriers F B M).length →
    I.length + 2 ≤ (Spill.carriers F B M).length
  totalRank : ∀ B M, Window B M → ∀ x, reaches F B x → x ∉ stage F → x &&& M ≠ x →
    ∀ I : Word, (sums I).Nodup → I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M)) →
    I.length + (erased F B M).length + 1 ≤ bridges F B
  mixing : ∀ B M, Window B M → ∀ x, reaches F B x → x ∉ stage F → x &&& M ≠ x →
    3 ≤ (Spill.carriers F B M).length ∧
    ((Spill.carriers F B M).length ≤ 3 →
      ∃ t, t ≠ 0 ∧ t ∈ free F B ∧ t &&& M = 0 ∧
        (∀ g ∈ Spill.carriers F B M, Spill.ext M g = t) ∧
        (∀ y, port F B y → Spill.onLine M t y) ∧
        (∀ g ∈ remnant F B, Spill.onLine M t g.1 ∧ Spill.onLine M t g.2 ∧ Spill.onLine M t (val g)))
  lowSets : F.length ≤ 76 → routedCost F = 95 →
    matchesSet (affected F) threeSets ∧ [0,3] ⊆ affected F ∧ 6 ∉ affected F
  spare : F.length ≤ 76 → routedCost F = 95 →
    34 ≤ LastPressure.pressure F ∧ LastPressure.pressure F + remainingSpare F +
      (if 2 ∈ affected F then 0 else 2) ≤ 37
  straight : F.length ≤ 77 → routedCost F = 95 → (branchBlocks F).length = 0 →
    affected F = [0,2,3] ∧ 1 ≤ Joint.paid F 7

theorem allCuts (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ CutObstruction F := by
  obtain ⟨F,p,n⟩ := Trim.timely h
  have m : Minimum F := ⟨p.valid.ok,p.shortest⟩
  have q := p.toLeast
  have prev : SharingObstruction F :=
    ⟨necessary m (by omega),q,allUsed q,fun _ _ => strictCost q,
      fun _ _ w k _ => oneCone q w k,fun _ a b => singletonPrice q a b,
      fun u _ => connected87 q u,lightRule q (by omega)⟩
  have red := Trim.toReduced p
  have s : Spill.ShortPatterns F := ⟨red.noTriangle,red.noUndo⟩
  refine ⟨F,n,prev,p,fun _ a _ b => stagePair q a b,fun _ _ w _ => Spill.rankFloor m w,
    fun _ _ w _ => Spill.nullity p w,
    fun _ _ w _ r a d _ b i => Nat.le_trans (Spill.jointDebt q w r a d b i).1 (Spill.jointDebt q w r a d b i).2,
    ?_,threeAt95 q,spareBound q,?_⟩
  · intro B M w x r a d
    refine ⟨Spill.threeMixed q s w r a d,?_⟩
    intro cap
    obtain ⟨t,z,u,e,v,b,j,_⟩ := Spill.lineTheorem p w cap r a d
    exact ⟨t,z,u,e,v,b,j⟩
  · intro a c b
    obtain ⟨j,t,k|k⟩ := edge95 p.valid a c
    · have := k.1
      omega
    exact Drop.straightSet p.valid a j t k

/-- Numerical consequences on one and the same cut. Here I can be any
    independent list in the span of the exterior parts, including a basis. -/
theorem cutInequalities (p : CutObstruction F) {M : Mask} {I : Word} (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((Spill.carriers F B M).map (Spill.ext M))) :
    let m := (Spill.carriers F B M).length
    let d := m - I.length
    let e := (erased F B M).length
    let a := (altered F B M).length
    2 ≤ d ∧ e ≤ d ∧ e < a ∧ 2 * a ≤ d * (d+1) ∧
    I.length + e + 1 ≤ bridges F B ∧
    (m = 3 → e ≤ 1) ∧
    (e = d → 0 < (Spill.returns F B M).length) := by
  have mix := (p.mixing B M w x r n bad).1
  have dbl := p.doubleRank B M w I nd s (by omega)
  have rk := p.pairRank B M w I nd s
  have k := displace p.selected w r n bad
  have z := Spill.jointDebt p.selected w r n bad nd s
  dsimp only
  refine ⟨by omega,by omega,k,Spill.nullityPrice p.selected.valid w nd s,by omega,?_,by omega⟩
  intro small
  have := Spill.alteredTwo (Trim.toReduced p.order) w small
  omega

/-- Two distinct nonzero exterior parts at active ports force a fourth
    physical mixed gate, even if arbitrarily many other gates cross. -/
theorem fourFromPorts (p : CutObstruction F) {M : Mask} (w : Window B M)
    (r : reaches F B x) (a : x ∉ stage F) (d : x &&& M ≠ x)
    (u : port F B y) (v : port F B z) (ny : y &&& ~~~M ≠ 0)
    (nz : z &&& ~~~M ≠ 0) (ne : y &&& ~~~M ≠ z &&& ~~~M) :
    4 ≤ (Spill.carriers F B M).length := by
  apply Nat.le_of_not_gt
  intro k
  obtain ⟨_,_,_,_,_,b,_⟩ := (p.mixing B M w x r a d).2 (by omega)
  exact ne (((b y u).resolve_left ny).trans ((b z v).resolve_left nz).symm)

theorem at76cuts (h : Computes G) (l : G.length ≤ 76) :
    ∃ F, F.length = 76 ∧ CutObstruction F ∧
      (routedCost F = 95 → matchesSet (affected F) threeSets ∧ remainingSpare F ≤ 3) := by
  obtain ⟨F,n,p⟩ := allCuts h (by omega)
  have := MC.unrestricted76 p.selected.valid.ok
  refine ⟨F,by omega,p,fun c => ⟨(p.lowSets (by omega) c).1,?_⟩⟩
  have b := p.spare (by omega) c
  omega

/-- Excluding the right hand side's witnesses is still open. -/
theorem optimalIffNoCuts : MC.Optimal88 ↔ ¬∃ F, CutObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoSharing.mp h ⟨F,p.toSharingObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨F,_,p⟩ := allCuts h (by omega)
  exact none ⟨F,p⟩
end
end MC.Cut.Strip.Fold.Triad.Core
