import LocalShift
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j k r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

/-- All mixed gates except the root directly read that root. -/
structure Star (F : List Gate) (B : Nat → Bool) (M : Mask) (a : Gate) : Prop where
  root : a ∈ carriers F B M
  equal : ∀ g ∈ carriers F B M, ext M g = ext M a
  rays : ∀ g ∈ carriers F B M, g ≠ a → Child a g

namespace Star
variable (s : Star F B M a)
include s

theorem rootGate (p : Valid F) (w : Window B M) :
    EitherGate a (val a &&& M) (ext M a) := by
  apply rootPair p w s.root
  intro h t j
  by_cases e : h = a
  · subst h;exact irreflexive p (mx s.root).1 j
  exact noCycle p (mx s.root).1 (mx t).1 (s.rays _ t e) j

theorem noJoin (p : Timely F) (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (m : g ∈ F) (u : across F whole B g) (e : EitherGate g (val b) (val c)) : False := by
  have block {b c : Gate} (k : c ∈ carriers F B M) (l : b ∈ carriers F B M)
      (t : EitherGate g (val b) (val c)) (j : b = a) : False := by
    subst b
    by_cases d : c = a
    · subst c
      exact acrossNonzero p.valid u (by rw [t.result];simp)
    exact noBack p.valid m (mx k).1 t.swap.left (s.rays c k d) t.result
  by_cases b1 : b = a
  · exact block mc mb e b1
  by_cases c1 : c = a
  · exact block mb mc e.swap c1
  have h : EitherGate b (val a) (val b ^^^ val a) := childPair (s.rays _ mb b1)
  have i : EitherGate c (val a) (val c ^^^ val a) := childPair (s.rays _ mc c1)
  exact Trim.noTriangle p (mx mb).1 (mx mc).1 m h.swap i.swap e

theorem closed (p : Timely F) (w : Window B M) : LocalClosed F B M := by
  intro g m u t
  by_cases l : g.1 &&& M = g.1
  · exact ⟨l,by unfold val at t;bv_decide⟩
  exfalso
  have r : g.2 &&& M ≠ g.2 := by unfold val at t;bv_decide
  have block {b : Gate} (k : b ∈ carriers F B M) (e : EitherGate g (val b) (ext M a)) : False := by
    have d := s.rootGate p.valid w
    by_cases h : b = a
    · subst b
      apply noCycle p.valid (mx s.root).1 m e.left
      change val g = a.1 ∨ val g = a.2
      rw [show val g = val a &&& M by rw [e.result];unfold ext;bv_decide]
      exact d.left
    exact Trim.noUndo p (mx s.root).1 (mx k).1 m d (childPair (s.rays _ k h)) e
  by_cases j : g.1 &&& M = 0
  · have q : g.2 &&& M ≠ 0 := by have := acrossNonzero p.valid u;unfold val at t this;bv_decide
    obtain ⟨c,mc,h,_⟩ := mixedParent p.valid w m u (.inr rfl) r q
    have e := s.equal _ mc
    apply block mc
    right;refine ⟨?_,h.symm⟩
    rw [←e];unfold ext;rw [h];unfold val at t;bv_decide
  obtain ⟨b,mb,h,_⟩ := mixedParent p.valid w m u (.inl rfl) l j
  by_cases q : g.2 &&& M = 0
  · have e := s.equal _ mb
    apply block mb
    left;refine ⟨h.symm,?_⟩
    rw [←e];unfold ext;rw [h];unfold val at t;bv_decide
  obtain ⟨c,mc,k,_⟩ := mixedParent p.valid w m u (.inr rfl) r q
  exact s.noJoin p mb mc m u (.inl ⟨h.symm,k.symm⟩)

end Star
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
