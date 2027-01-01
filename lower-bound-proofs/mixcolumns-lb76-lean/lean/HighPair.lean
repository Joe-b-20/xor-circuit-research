import CrossingCertificate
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
open TwoGap.Shear (odd)

/-- The value 15 cannot be the first nonzero even value to appear.
For every other candidate, keep just the singleton values, their
translates, zero, and the candidate. -/
private def highClosed (m : Nib) : List Nib :=
  let B : List Nib := [0,1,2,4,8]
  if m = 15 then B else B ++ B.map (fun x => m ^^^ x)

private theorem highCheck : ∀ m : Nib, TwoGap.Shear.parity m = false →
    ([0,1,2,4,8] : List Nib) ⊆ highClosed m ∧
    (∀ a ∈ highClosed m, ∀ b ∈ highClosed m,
      (TwoGap.Shear.parity (a ^^^ b) = false → a ^^^ b ≠ 0 → a ^^^ b = m) →
      a ^^^ b ∈ highClosed m) ∧
    ¬([14,13,11,7] : List Nib) ⊆ highClosed m := by decide +kernel

/-- A trace reaching every triple needs two distinct nonzero even
stripe-seven nibbles on inactive wires. -/
theorem highPair (trace : ∀ (P : Nib → Prop),
    (∀ z ∈ ([0,1,2,4,8] : List Nib), P z) →
    (∀ x ∈ wires F, ¬Triple.act x → ∀ a b : Nib, P a → P b → nib 7 x = a ^^^ b → P (nib 7 x)) →
    ∀ z ∈ ([14,13,11,7] : List Nib), P z) :
    ∃ z ∈ wires F, ∃ w ∈ wires F, ¬Triple.act z ∧ ¬Triple.act w ∧
      nib 7 z ≠ 0 ∧ nib 7 w ≠ 0 ∧ odd z = false ∧ odd w = false ∧ nib 7 z ≠ nib 7 w := by
  have escape (m : Nib) (even : TwoGap.Shear.parity m = false) :
      ∃ z ∈ wires F, ¬Triple.act z ∧ nib 7 z ≠ 0 ∧ odd z = false ∧ nib 7 z ≠ m := by
    apply Classical.byContradiction
    intro no
    obtain ⟨init,step,miss⟩ := highCheck m even
    apply miss
    apply trace (fun z => z ∈ highClosed m) (fun _ h => init h)
    intro x h u a b p q e
    rw [e]
    apply step a p b q
    intro j k
    rw [←e] at j k ⊢
    exact Classical.byContradiction (fun d => no ⟨x,h,u,k,j,d⟩)
  obtain ⟨z,h,a,b,c,_⟩ := escape 0 (by decide)
  obtain ⟨w,k,u,v,o,t⟩ := escape (nib 7 z) c
  exact ⟨z,h,w,k,a,u,b,v,c,o,t.symm⟩
end MC.Cut.Strip.Fold.Triad.Exterior
