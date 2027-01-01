import SpillPair
import Displace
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
variable {M : Mask} {I : Word} {a b c : Gate}

theorem localDependency (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (a : x &&& M ≠ x) :
    Pairing F B M ∨ Triple F B M := by
  obtain ⟨g,m,u,v,l⟩ := findLivePaid p w r n a
  exact payment p.valid w m u v (fun z => (of_decide_eq_true l).2.2 (List.mem_cons.mpr (.inl z)))

/-- Arbitrary independent witnesses for the exterior span must leave at
least one unit of slack among the gates that carry both kinds of bits. -/
theorem rankDebt (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (a : x &&& M ≠ x)
    (nd : (sums I).Nodup)
    (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    I.length + 1 ≤ (carriers F B M).length := by
  obtain ⟨g,m,_,e⟩ := dependent (localDependency p w r n a)
  have q : sums ((carriers F B M).map (ext M)) ⊆ sums (otherParts F B M g) := by
    apply Innovations.included
    intro y k
    obtain ⟨h,j,rfl⟩ := List.mem_map.mp k
    by_cases b : h = g
    · subst h;exact e
    exact MC.Reverse.memberSum (List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨j,by simp [b]⟩,rfl⟩)
  have h := subLen nd (Innovations.included (s.trans q))
  rw [Innovations.sumsize,Innovations.sumsize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),
    otherParts,List.length_map] at h
  have z : ((carriers F B M).filter (fun a => a != g)).length < (carriers F B M).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨g,m,by simp⟩
  omega

theorem omitStripe (s : i ∈ positions) (absent : ∀ y, target B y → y &&& stripe i = 0) :
    Window B (~~~stripe i) := by
  have h : ∀ i ∈ positions, ∀ j ∈ positions, stripe j &&& ~~~stripe i = 0 ∨
      stripe j &&& ~~~stripe i = stripe j := by native_decide
  exact ⟨h i s,fun y v => by have := absent _ v;bv_decide⟩

/-- Apply the test separately to every stripe absent from the selected outputs. -/
theorem stripeCut (p : Least F) (s : i ∈ positions)
    (absent : ∀ y, target B y → y &&& stripe i = 0)
    (r : reaches F B x) (n : x ∉ stage F) (a : x &&& stripe i ≠ 0) :
    2 ≤ (carriers F B (~~~stripe i)).length ∧
      (Pairing F B (~~~stripe i) ∨ Triple F B (~~~stripe i)) := by
  have q := localDependency p (omitStripe s absent) r n (fun z => a (by bv_decide))
  exact ⟨two q,q⟩
#print axioms rankDebt
#print axioms stripeCut
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
