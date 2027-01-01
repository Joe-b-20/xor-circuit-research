import SpillUnique
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M : Mask} {a b c : Gate}

structure TwoKinds (F : List Gate) (B : Nat → Bool) (M : Mask) (a b c : Gate) : Prop where
  cap : (carriers F B M).length ≤ 3
  ma : a ∈ carriers F B M
  mb : b ∈ carriers F B M
  mc : c ∈ carriers F B M
  ne : a ≠ b
  eq : ext M a = ext M b
  diff : ext M a ≠ ext M c
  source : val a ^^^ val b ∈ free F B

namespace TwoKinds

variable (q : TwoKinds F B M a b c)
include q

theorem cover (m : g ∈ carriers F B M) : g = a ∨ g = b ∨ g = c := by
  have h : a ≠ c := fun s => q.diff (by rw [s])
  have k : b ≠ c := fun s => q.diff (q.eq.trans (by rw [s]))
  exact capThree q.cap q.ma q.mb q.mc (by simp [h,k,q.ne]) m

theorem different (u : g ∈ carriers F B M) (v : h ∈ carriers F B M)
    (d : g ≠ h) (e : ext M g = ext M h) : (g = a ∧ h = b) ∨ (g = b ∧ h = a) := by
  have y := q.diff
  have j : ext M b ≠ ext M c := fun t => y (q.eq.trans t)
  rcases q.cover u with l|l|l <;> rcases q.cover v with k|k|k <;> grind

theorem part (u : g ∈ carriers F B M) : ext M g = ext M a ∨ ext M g = ext M c := by
  rcases q.cover u with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inl q.eq.symm
  exact .inr rfl

theorem equation (p : Valid F) (w : Window B M)
    (m : g ∈ F) (t : across F whole B g) (z : mustPay M g)
    (l : val g &&& M ≠ 0) : uses g (a,b) := by
  have step {u v : Gate} (mu : u ∈ carriers F B M) (mv : v ∈ carriers F B M) (d : u ≠ v)
      (e : ext M u = ext M v) (x : val u ∈ eqn g) (y : val v ∈ eqn g) : uses g (a,b) := by
    rcases q.different mu mv d e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact decide_eq_true ⟨q.ne,x,y⟩
    exact decide_eq_true ⟨q.ne,y,x⟩
  obtain ⟨x,y,h⟩ := of_decide_eq_true z
  by_cases u : g.1 &&& M = g.1
  · obtain ⟨j,v,k,d⟩ := mixedParent p w m t (.inr rfl) (h.resolve_left (not_not.mpr u)) y
    have n : val g &&& M ≠ val g := by
      have := h.resolve_left (not_not.mpr u)
      unfold val;bv_decide
    exact step v (mix m t l n) d (by unfold ext;rw [k];unfold val;bv_decide)
      (by simp [eqn,k]) (by simp [eqn])
  obtain ⟨j,v,k,d⟩ := mixedParent p w m t (.inl rfl) u x
  by_cases s : g.2 &&& M = g.2
  · have n : val g &&& M ≠ val g := by unfold val;bv_decide
    exact step v (mix m t l n) d (by unfold ext;rw [k];unfold val;bv_decide)
      (by simp [eqn,k]) (by simp [eqn])
  obtain ⟨i,f,e,r⟩ := mixedParent p w m t (.inr rfl) s y
  have ne : j ≠ i := by intro b;subst i;have h := k.symm.trans e;apply l;unfold val;bv_decide
  apply step v f ne _ (by simp [eqn,k]) (by simp [eqn,e])
  by_cases clean : val g &&& M = val g
  · unfold ext;rw [k,e];unfold val at clean;bv_decide
  have v1 := q.part v
  have v2 := q.part f
  have v3 := q.part (mix m t l clean)
  have e1 := (mx q.ma).2.2.2
  have e2 := (mx q.mc).2.2.2
  have e3 : ext M g = ext M j ^^^ ext M i := by unfold ext;rw [k,e];unfold val;bv_decide
  bv_decide

theorem onlyPaid (p : Valid F) (w : Window B M) (m : g ∈ altered F B M) :
    uniquePayment F B M g := by
  obtain ⟨k,t,s,l⟩ := members m
  have u := q.equation p w k t s l
  exact fun _ h i j v => pairUnique p h k (mx q.ma).1 (mx q.mb).1 (q.equation p w h i j v) u

theorem eraseEmpty (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x) :
    erased F B M = [] ∧ ∃ g, uniquePayment F B M g := by
  have y := displace p w r n bad
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt y)
  have u := q.onlyPaid p.valid w m
  have d : (altered F B M).Nodup := ((gatesND p.valid.fr).filter _).filter _
  have e : (altered F B M).length ≤ 1 := by
    apply subLen (ys:=[g]) d
    intro j h
    obtain ⟨t,a,b,c⟩ := members h
    exact List.mem_singleton.mpr (u j t a b c)
  exact ⟨List.length_eq_zero_iff.mp (by omega),g,u⟩
end TwoKinds
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
