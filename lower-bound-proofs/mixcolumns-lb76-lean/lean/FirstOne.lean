import KeyChi
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}

open TwoHoles (axes in12 sumsContains)
variable {K : Mask}

theorem firstOne (p : Computes F) :
    ∃ g ∈ F.filter incoming, nib 1 (tail g) = 0 ∧ nib 1 (val g) ≠ 0 ∧
      nib 1 (edge g) = nib 1 (val g) := by
  let P := ∃ g ∈ F.filter incoming, nib 1 (tail g) = 0 ∧ nib 1 (val g) ≠ 0 ∧
      nib 1 (edge g) = nib 1 (val g)
  have q : ¬quiet (row 1) := by native_decide
  have t : nib 1 (row 1) ≠ 0 := by native_decide
  have m := p.2 (row 1) (by native_decide)
  revert q t
  apply ancestors (P := fun y => ¬quiet y → nib 1 y ≠ 0 → P) p.1 _ _ m
  · intro y j _ r s
    have spec : inputs.all (fun x => quiet x || nib 1 x == 0) := by native_decide
    exact (s (beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp spec _ j)).resolve_left r))).elim
  intro g i l r u z
  by_cases t : incoming g
  · have ⟨_,e,nt⟩ := edgeData t
    by_cases a : nib 1 (tail g) = 0
    · refine ⟨g,List.mem_filter.mpr ⟨i,t⟩,a,z,?_⟩
      rw [←e,nibXor,a]
      exact BitVec.xor_zero
    unfold tail at nt a
    by_cases b : quiet g.1
    · rw [if_pos b] at nt a
      exact r nt a
    rw [if_neg b] at nt a
    exact l nt a
  have x : ¬quiet g.1 := by intro h; exact t (by simp [incoming,u,h])
  have y : ¬quiet g.2 := by intro h; exact t (by simp [incoming,u,h])
  by_cases s : nib 1 g.1 = 0
  · apply r y
    intro h
    apply z
    rw [val,nibXor,s,h]
    rfl
  exact l x s
end MC.Cut.Strip.Fold.Triad.Exterior
