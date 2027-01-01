import MissingTriple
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
open Core.Trim TwoHoles
variable {K : Mask}

private theorem firstStripeCut (x : Mask) : nib 1 (x &&& in12) = nib 1 x := by
  unfold nib in12 stripe
  bv_decide

/-- Repetitions agreeing on the projected stripes introduce no new
stripe-one nibbles, so only one effective repetition is needed. -/
theorem missingEffective (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (n : effective F = 1)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (nz : K ≠ 0) : ∃ t ∈ axes 1, ¬∃ x ∈ wires F, key x = K ∧ nib 1 x = nib 1 (row t) := by
  obtain ⟨A,f,sz,sup⟩ := encodeRoots F
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (sz.trans n)
  let R := [nib 1 a, nib 1 (f K)]
  have root (x : Mask) (m : x ∈ base F) (k : key x = K) : nib 1 x ∈ R := by
    rw [←firstStripeCut x]
    rcases sup x m with t|⟨u,mu,_,t⟩
    · rw [t,k]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [t,List.mem_singleton.mp mu,firstStripeCut]
    exact List.mem_cons_self
  exact missingWithRoots p out u8 rfl root h nz
end MC.Cut.Strip.Fold.Triad.Exterior
