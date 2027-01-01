import OneIncidence
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

namespace Shear
open MC.Side (Val)
open MC.Bipolar (distinctKeys scored)

private def missing : List (List Nib) :=
  [[2,8],[1,4],[7,8],[6,11,13],[7,9,14],[6,8,14],[2,4,6],[1,14],[3,6,9,12],[2,13],
   [4,9,13],[1,6,7],[4,11],[1,8,9],[2,9,11],[1,2,3],[4,8,12],[11,14],[3,4,7],[3,8,11],
   [4,14],[8,13],[2,7],[1,12,13],[7,11,12],[7,13],[2,12,14],[1,11],[3,13,14]]

def tests := missing.map fun R => twelveLabels.filter fun t => !R.contains t

theorem facts : ∀ x : Val, x ∉ MC.Side.base ++ MC.Side.targets →
    (needed x).Nodup ∧ 0 ∉ needed x ∧
    (9 ≤ (needed x).length ∨ ((needed x).length = 8 ∧ ∀ t ∈ needed x, parity t = true)) ∧
    ∃ T ∈ tests, T ⊆ needed x := by native_decide

def score4 (L : List Nib) (t : Nib) :=
  L.contains t || L.any fun a => L.contains (a ^^^ t)
theorem fourTest : ∀ a b c d : Nib, tests.all fun T =>
    !(T.all (score4 [a,b,c,d])) := by native_decide

theorem pad4 (L : List Nib) (h : L.length ≤ 4) :
    ∃ a b c d, L ⊆ [a,b,c,d] := by
  match L with
  | [] => exact ⟨0,0,0,0,by simp⟩
  | [a] => exact ⟨a,0,0,0,by simp⟩
  | [a,b] => exact ⟨a,b,0,0,by simp⟩
  | [a,b,c] => exact ⟨a,b,c,0,by simp⟩
  | [a,b,c,d] => exact ⟨a,b,c,d,List.Subset.refl _⟩
  | _::_::_::_::_::_ => simp at h

theorem fiveNine {α : Type} (f b : α → Nib) {U : List α} {x : Val} (nx : x ∉ MC.Side.base ++ MC.Side.targets)
    (h : ∀ t ∈ needed x, scored f b U t)
    (nz : ∀ u ∈ U, f u ≠ 0)
    (l : U.length ≤ 7) :
    5 ≤ (distinctKeys f U).length ∧
    18 ≤ 2 * (distinctKeys f U).length + (U.length - (distinctKeys b U).length + 1) *
      (U.length - (distinctKeys b U).length) := by
  obtain ⟨nd,z,n,⟨T,m,i⟩⟩ := facts x nx
  constructor
  · apply Nat.le_of_not_gt;intro r
    obtain ⟨a,b',c,d,p⟩ := pad4 (distinctKeys f U) (by omega)
    have yes : T.all (score4 [a,b',c,d]) = true := by
      apply List.all_eq_true.mpr
      intro t v
      rcases h t (i v) with ⟨u,w,rfl⟩|⟨u,w,s,j,_,rfl⟩
      · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (p (MC.Bipolar.mem f w))))
      apply Bool.or_eq_true_iff.mpr;right
      apply List.any_eq_true.mpr
      refine ⟨f u,p (MC.Bipolar.mem f w),?_⟩
      rw [show f u ^^^ (f u ^^^ f s) = f s by bv_decide]
      exact List.contains_iff_mem.mpr (p (MC.Bipolar.mem f j))
    have no := List.all_eq_true.mp (fourTest a b' c d) T m
    rw [yes] at no;contradiction
  rcases n with n|⟨n,k⟩
  · have := MC.Bipolar.scoredBound f b nd z h
    omega
  have someEven : ∃ u ∈ U, parity (f u) = false := by
    apply Classical.byContradiction
    intro no
    have par (u : α) (w : u ∈ U) : parity (f u) = true := by
      cases eq : parity (f u)
      · exact (no ⟨u,w,eq⟩).elim
      rfl
    have sub : needed x ⊆ distinctKeys f U := by
      intro t w
      rcases h _ w with ⟨v,u,rfl⟩|⟨v,u,s,j,_,rfl⟩
      · exact MC.Bipolar.mem f u
      have := k _ w
      have q := par _ u
      have r := par _ j
      unfold parity at this q r
      bv_decide
    have := subLen nd sub
    have := MC.Bipolar.length f U
    omega
  obtain ⟨u,v,y⟩ := someEven
  have out : f u ∉ needed x := fun w => by have := k _ w;rw [y] at this; contradiction
  have extra := MC.Bipolar.scoredBound f b (T:=f u :: needed x) (List.nodup_cons.mpr ⟨out,nd⟩)
    (fun q => (List.mem_cons.mp q).elim (Ne.symm (nz _ v)) z) (fun t w => by
      rcases List.mem_cons.mp w with rfl|m
      · exact .inl ⟨u,v,rfl⟩
      exact h _ m)
  rw [List.length_cons] at extra
  omega

theorem notFour {x : MC.Side.Val} (nx : x ∉ MC.Side.base ++ MC.Side.targets)
    (L : List Nib) (n : L.length ≤ 4)
    (h : ∀ t ∈ needed x, t ∈ L ∨ ∃ u ∈ L, ∃ v ∈ L, u ^^^ v = t) : False := by
  obtain ⟨T,m,i⟩ := (facts x nx).2.2.2
  obtain ⟨a,b,c,d,p⟩ := pad4 L n
  have yes : T.all (score4 [a,b,c,d]) = true := by
    apply List.all_eq_true.mpr
    intro t v
    rcases h t (i v) with w|⟨u,w,s,j,rfl⟩
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (p w)))
    apply Bool.or_eq_true_iff.mpr;right
    apply List.any_eq_true.mpr
    refine ⟨u,p w,?_⟩
    rw [show u ^^^ (u ^^^ s) = s by bv_decide]
    exact List.contains_iff_mem.mpr (p j)
  have no := List.all_eq_true.mp (fourTest a b c d) T m
  rw [yes] at no;contradiction
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap

