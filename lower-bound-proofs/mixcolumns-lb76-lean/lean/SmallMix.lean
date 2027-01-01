import LocalPair
import SpillBudget
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

theorem capTwo {L : List Gate} (cap : L.length ≤ 2) (m : a ∈ L) (n : b ∈ L)
    (d : a ≠ b) (v : c ∈ L) (k : c ≠ a) : c = b := by
  apply Classical.byContradiction;intro t
  have z := subLen (ys:=L) (xs:=[c,a,b]) (by simp [d,k,t]) (by simp [m,n,v])
  simp at z;omega

theorem equalExt (cap : (carriers F B M).length ≤ 2) (pair : Pairing F B M)
    (m : a ∈ carriers F B M) (n : b ∈ carriers F B M) : ext M a = ext M b := by
  obtain ⟨u,i,v,j,d,e,_⟩ := pair
  have eq (h) (y : h ∈ carriers F B M) : ext M h = ext M u := by
    by_cases z : h = u
    · rw [z]
    rw [capTwo cap i j d y z,e]
  exact (eq _ m).trans (eq _ n).symm

/-- If a mixed value has no mixed parent, its two components
    are precisely its two operands. -/
theorem rootPair (p : Valid F) (w : Window B M) (m : a ∈ carriers F B M)
    (u : ∀ h ∈ carriers F B M, ¬ Child h a) :
    hasParents a (val a &&& M) (ext M a) := by
  obtain ⟨t,k,i,j⟩ := mx m
  have arg (x) (r : x = a.1 ∨ x = a.2) : x &&& M = 0 ∨ x &&& M = x := by
    apply Classical.byContradiction;intro d
    obtain ⟨h,q,v,_⟩ := mixedParent p w t k r (fun b => d (.inr b)) (fun b => d (.inl b))
    exact u h q (by rw [←v] at r;exact r)
  have l := arg a.1 (.inl rfl)
  have r := arg a.2 (.inr rfl)
  unfold hasParents;unfold ext at *;unfold val at *
  bv_decide

theorem childPair (m : Child a b) :
    hasParents b (val a) (val b ^^^ val a) := by
  unfold Child at m;unfold hasParents;unfold val at *;bv_decide

theorem noBack (p : Valid F) (m : g ∈ F) (n : h ∈ F)
    (c : Child h g) (k : Child a h) (e : val g = val a ^^^ val h) : False := by
  apply noCycle p n m c
  unfold Child at k ⊢;unfold val at *;bv_decide

/-- A local crossing with one mixed parent must either undo an earlier
    exterior addition or combine two sibling sums. -/
structure ShortPatterns (F : List Gate) : Prop where
  siblings : ∀ a ∈ F, ∀ b ∈ F, ∀ g ∈ F, ∀ u v t, hasParents a u t →
    hasParents b v t → hasParents g (val a) (val b) → False
  undo : ∀ a ∈ F, ∀ b ∈ F, ∀ g ∈ F, ∀ u v t, hasParents a u t →
    hasParents b (val a) v → hasParents g (val b) t → False

theorem noCleanChild (p : Valid F) (w : Window B M) (s : ShortPatterns F)
    (cap : (carriers F B M).length ≤ 2) (pair : Pairing F B M)
    (m : g ∈ F) (t : across F whole B g) (l : val g &&& M = val g)
    (q : a ∈ carriers F B M) (f : hasParents g (val a) y) : False := by
  have c : Child a g := f.elim (fun e => .inl e.1.symm) (fun e => .inr e.2.symm)
  have v := (mx q).1
  have aa := (mx q).2.2.2
  have eq := f.eq
  have yy : y &&& ~~~M = ext M a := by unfold ext;bv_decide
  by_cases z : y &&& M = 0
  · have e : y = ext M a := by unfold ext at *;bv_decide
    rw [e] at f
    by_cases k : ∃ b ∈ carriers F B M, Child b a
    · obtain ⟨b,n,i⟩ := k
      have j := (mx n).1
      have ne : b ≠ a := fun r => irreflexive p v (r ▸ i)
      have d := rootPair p w n (by
        intro h u r
        have x : h ≠ b := fun e => irreflexive p j (e ▸ r)
        have := capTwo cap n q ne u x
        subst h;exact noCycle p j v i r)
      rw [equalExt cap pair n q] at d
      exact s.undo b j a v g m _ _ _ d (childPair i) f
    have d := rootPair p w q (fun h u i => k ⟨h,u,i⟩)
    apply noCycle p v m c
    have e1 : val g = val a &&& M := by unfold ext at *;bv_decide
    change val g = a.1 ∨ val g = a.2
    rw [e1]
    exact d.elim (fun r => .inl r.1.symm) (fun r => .inr r.2.symm)
  have ny : y &&& M ≠ y := by unfold ext at *;bv_decide
  obtain ⟨b,n,e,_⟩ := mixedParent p w m t
    (f.elim (fun h => .inr h.2.symm) (fun h => .inl h.1.symm)) ny z
  subst y
  have j := (mx n).1
  have ub : Child b g := f.elim (fun e => .inr e.2.symm) (fun e => .inl e.1.symm)
  have ne : a ≠ b := by
    intro d;subst b;apply acrossNonzero p t;rw [eq];simp
  have da := rootPair p w q (by
    intro h u r
    have x : h ≠ a := fun e => irreflexive p v (e ▸ r)
    have := capTwo cap q n ne u x
    subst h
    exact noBack p m v c r (eq.trans (BitVec.xor_comm ..)))
  have db := rootPair p w n (by
    intro h u r
    have x : h ≠ b := fun e => irreflexive p j (e ▸ r)
    have := capTwo cap n q ne.symm u x
    subst h
    exact noBack p m j ub r eq)
  rw [equalExt cap pair n q] at db
  exact s.siblings a v b j g m _ _ _ da db f
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
