import ArchExtra
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
def Limits (F : List Gate) (t w : Nat) (X Y : Mask) :=
  let m := (chargedArms F Y).length
  (w ≠ 7 → t = 7 ∧ 78 + m ≤ F.length) ∧
  (t ≠ 7 → w = 7 → 74 + m ≤ F.length ∧ (dot 15 (nib w Y) → 78 + m ≤ F.length)) ∧
  (X = Y → F.length = 79 ∧ m = 2 ∧ t = 7 ∧ w = 7 ∧ ¬dot 15 (nib w Y))

theorem limitsOf (p : Valid F) (l : F.length ≤ 79) (rich : Rich F)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Uniform F s w Y) (nf : ¬Forked F r) : Limits F t w X Y := by
  have z : InPlane F X Y := by
    intro i d h
    rcases k _ (affectedOf p h) with e|e
    · rw [e] at h;exact .inr (.inl (b.imports _ h))
    rw [e] at h;exact .inr (.inr (.inl (c.imports _ h)))
  refine ⟨?_,?_,?_⟩
  · intro h
    by_cases a : t = 7
    · subst t;exact ⟨rfl,mixedPrice p k b c nf rich h⟩
    have := ordinary80 p b.pos c.pos b.lane c.lane b.st c.st b.ne c.ne a h z
    omega
  · intro a h;subst w
    have ne : X ≠ Y := by
      intro e
      have h1 := b.lane;have h2 := c.lane
      have := stripeApart b.pos c.pos a
      apply b.ne;unfold localTo at h1 h2;bv_decide
    have u := planePrice p b.pos c.pos b.lane c.lane b.st c.st b.ne c.ne a z
    have y := twoExtraArms p b c ne
    rw [price,if_neg a,price,if_pos rfl] at u
    split at u
    · exact ⟨by omega,fun _ => by omega⟩
    next nh => exact ⟨by omega,fun l => (nh l).elim⟩
  intro e;subst X
  have g : Global F w Y := by
    refine ⟨p,c.st,c.pos,c.lane,c.ne,?_⟩
    intro i d h
    rcases k _ (affectedOf p h) with u|u
    · rw [u] at h;exact b.imports _ h
    rw [u] at h;exact c.imports _ h
  have u := linePrice g
  have m := armsTwo b p
  have tw : t = w := by
    apply Classical.byContradiction;intro a
    have h1 := b.lane;have h2 := c.lane
    have := stripeApart b.pos c.pos a
    apply b.ne;unfold localTo at h1 h2;bv_decide
  unfold price at u;split at u
  · split at u
    · omega
    next nh => exact ⟨by omega,by omega,by omega,by omega,nh⟩
  omega

theorem forceLast (p : Valid F) (l : F.length ≤ 79) (c : Uniform F s w Y)
    (z : Limits F t w X Y) (n : 2 ≤ (arrivals F s).length ∨ F.length ≤ 78 ∧ 1 ≤ (arrivals F s).length) :
    w = 7 ∧ (t ≠ 7 → ¬dot 15 (nib w Y)) := by
  have m := uniformCount p c
  have h : w = 7 := by
    apply Classical.byContradiction;intro u;have := (z.1 u).2;omega
  exact ⟨h,fun a e => by have := (z.2.1 a h).2 e;omega⟩
end Bridge

end
end MC.Cut.Strip.Fold
