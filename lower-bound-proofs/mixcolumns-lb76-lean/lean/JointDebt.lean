import PortDepend
import EntryEquality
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

/-- The payment for changing both operands may be a shared gate whose
    output is local. Count those results separately from mixed carriers. -/
def returns (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (altered F B M).filter (fun g => val g &&& M == val g)

theorem payUnion (F : List Gate) (B : Nat → Bool) (M : Mask) :
    (altered F B M).length ≤ (F.filter (paidMix F B M)).length + (returns F B M).length ∧
    (carriers F B M).length + (returns F B M).length ≤ bridges F B := by
  let L := fun g : Gate => val g &&& M == val g
  let P := fun g : Gate => across F whole B g && (mustPay M g && live F M g)
  let R := fun g : Gate => P g && L g
  have e : altered F B M = F.filter P := by rw [altered,List.filter_filter];apply List.filter_congr;intro g _;exact Bool.and_comm _ _
  have f : returns F B M = F.filter R := by rw [returns,e,List.filter_filter];apply List.filter_congr;intro g _;exact Bool.and_comm _ _
  have dual (v n : Mask) : v &&& n = v ↔ v &&& ~~~n = 0 := by bv_decide
  have a (g : Gate) (q : P g) (u : ¬L g) : paidMix F B M g := by
    obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp q
    have k := (Bool.and_eq_true_iff.mp d).2
    have v : val g &&& M ≠ 0 := fun z => (of_decide_eq_true k).2.2 (List.mem_cons.mpr (.inl z))
    have t : val g &&& M ≠ val g := fun z => u (beq_iff_eq.mpr z)
    have c : val g &&& ~~~M ≠ 0 := fun q => t ((dual _ _).mpr q)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨b,decide_eq_true ⟨v,c⟩⟩,k⟩
  have h (g : Gate) (q : mixed F B M g) : across F whole B g ∧ ¬L g := by
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp q
    have v := (of_decide_eq_true c).2
    exact ⟨b,fun z => by have t : val g &&& M = val g := beq_iff_eq.mp z;exact v ((dual _ _).mp t)⟩
  rw [e,f,carriers,bridges]
  suffices ∀ G : List Gate,
      (G.filter P).length ≤ (G.filter (paidMix F B M)).length + (G.filter R).length ∧
      (G.filter (mixed F B M)).length + (G.filter R).length ≤ (G.filter (across F whole B)).length from this F
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    have n : R g ↔ P g ∧ L g := Bool.and_eq_true_iff
    have j : P g → across F whole B g := fun d => (Bool.and_eq_true_iff.mp d).1
    have t := a g
    have k := h g
    simp only [List.filter_cons,apply_ite List.length,List.length_cons]
    grind

theorem jointDebt (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (a : x &&& M ≠ x)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + (erased F B M).length + 1 ≤
      (carriers F B M).length + (returns F B M).length ∧
    (carriers F B M).length + (returns F B M).length ≤ bridges F B := by
  have d := displace p w r n a
  have h := rankAndLive p.valid w nd s
  have b := payUnion F B M
  omega

/-- A tight minimum forces a shared gate with a local result
    obtained by cancelling two identical, nonzero exterior parts. -/
theorem tightReturn (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (a : x &&& M ≠ x)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (eq : (erased F B M).length + I.length = (carriers F B M).length) :
    ∃ g ∈ returns F B M, ∃ j ∈ carriers F B M, ∃ k ∈ carriers F B M,
      j ≠ k ∧ val j = g.1 ∧ val k = g.2 ∧ ext M j = ext M k := by
  have h := jointDebt p w r n a nd s
  obtain ⟨g,t⟩ := List.exists_mem_of_length_pos (show 0 < (returns F B M).length by omega)
  obtain ⟨m,c⟩ := List.mem_filter.mp t
  have z : val g &&& M = val g := beq_iff_eq.mp c
  obtain ⟨q,b,u,l⟩ := members m
  obtain ⟨v,d,f⟩ := of_decide_eq_true u
  obtain ⟨j,y,i,_⟩ := mixedParent p.valid w q b (.inl rfl) (by unfold val at z;bv_decide) v
  obtain ⟨k,e,o,_⟩ := mixedParent p.valid w q b (.inr rfl) (by unfold val at z;bv_decide) d
  refine ⟨g,t,j,y,k,e,?_,i,o,?_⟩
  · intro same
    subst k
    unfold val at l;bv_decide
  · unfold ext
    rw [i,o]
    unfold val at z;bv_decide

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
