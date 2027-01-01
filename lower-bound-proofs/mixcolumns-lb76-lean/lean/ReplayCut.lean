import ReplayEnds
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical
abbrev Selection := Mask → Mask → Prop
variable {D : Selection}

/-- The selection depends only on a wire and its projected value.
Consequently equal views across a handoff have the same decision. -/
def replaceView (H : List Gate) (D : Selection) (i : Nat) (x : Mask) :=
  if D x (seeAt i x) ∧ seeAt i x ∉ (0:Mask)::stage H then 0 else seeAt i x

def omitted (D : Selection) (i : Nat) (g : Gate) :=
  D (val g) (seeAt i (val g))

def lossCount (F : List Gate) (D : Selection) :=
  ((slots F).filter fun a => decide (omitted D a.1 a.2)).length

/-- Only values used across the boundary must be supplied. The equation
at an omitted gate imposes no condition on its parents. -/
structure BoundarySupply (F H : List Gate) (D : Selection) : Prop where
  cover : stage F ⊆ stage H
  output : ∀ i ∈ positions, ∀ x ∈ primary (col i), ¬D x x
  read : ∀ g ∈ F, ∀ i ∈ usesAt F g, ¬omitted D i g →
    ∀ x, (x = g.1 ∨ x = g.2) → D x (seeAt i x) → seeAt i x ∈ (0:Mask)::stage H

theorem freeView (n : omitted D i g) :
    replaceView H D i (val g) ∈ (0:Mask)::stage H := by
  rw [replaceView];split
  · exact List.mem_cons_self
  next e => exact Classical.byContradiction fun c => e ⟨n,c⟩

theorem BoundarySupply.legal (p : Valid F) (b : BoundarySupply F H D) :
    WithBase F H whole (replaceView H D) := by
  have y := Flow.ordinary p whole
  refine ⟨?_,?_,?_,?_⟩
  · intro i s _ x m
    rw [replaceView];split
    · exact List.mem_cons_self
    exact List.mem_cons.mpr ((List.mem_cons.mp (y.start i s trivial x m)).imp_right
      fun w => b.cover w)
  · intro i s _ x m
    simp only [replaceView,Lens.dest s m,b.output i s x m,false_and,if_false]
  · intro i s _ d x m u n
    obtain ⟨e,l⟩ := y.handoff i s trivial d x m u n
    simp only [replaceView,← e]
    split <;> simp [l]
  intro g m i u _ nz ns _
  have a : ¬omitted D i g := fun c =>
    (List.mem_cons.mp (freeView (H:=H) c)).elim nz ns
  have z (x) (h : x = g.1 ∨ x = g.2) :
      replaceView H D i x = seeAt i x :=
    if_neg fun k => k.2 (b.read g m i u a x h k.1)
  rw [z g.1 (.inl rfl),z g.2 (.inr rfl),replaceView,if_neg (fun c => a c.1)]
  exact (Lens.linear i g).symm

theorem BoundarySupply.price (p : Valid F) (w : wellFormed H) (f : Fresh H)
    (b : BoundarySupply F H D) :
    88 + kept F + lossCount F D ≤ routedCost F + kept H := by
  have t := chargedCost p w f (b.legal p)
  have v : lossCount F D ≤ Lens.saving F (tax F H (replaceView H D)) := by
    apply subLen ((slotsDistinct p).filter _)
    intro a m
    obtain ⟨s,k⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨s,?_⟩
    rcases List.mem_cons.mp (freeView (H:=H) (of_decide_eq_true k)) with z|z <;>
      simp [tax,z]
  omega

/-- Physical form, at every routed cost. -/
theorem physical (p : Valid F) (w : wellFormed H) (f : Fresh H)
    (b : BoundarySupply F H D) (l : kept H ≤ kept F + t) :
    88 + Routes.absent F + lossCount F D ≤ F.length + repeats F + t := by
  have := b.price p w f
  have := Routes.balance F
  omega

end
end MC.Cut.Strip.Replay
