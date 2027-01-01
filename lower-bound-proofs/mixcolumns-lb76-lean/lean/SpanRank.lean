import SpanClose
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
/-- If all imports lie on stripe seven, each entry has exactly one nonzero
foreign operand. Thus bounding imports by a plane also bounds the operands. -/
theorem Flat.ofImports (p : Valid F) (h : Seven F) (w : InPlane F X Y) : Flat F X Y := by
  intro x f
  obtain ⟨n,r,a,m,k⟩ := f
  have t := singleRaw p m (onStage p ((sevenIff p).mp h) m)
  have y : signal F a = x := by
    unfold Portals.signal Flow.incoming
    rcases t with ⟨z,b⟩|⟨z,b⟩ <;> rcases k with d|d <;> bv_decide
  exact y ▸ w r a m

theorem noThree (f : Flat F X Y) : ¬Independent3 F := by
  rintro ⟨A,B,C,a,b,c,n,h⟩
  have x := f _ a
  have y := f _ b
  have z := f _ c
  have u := a.1
  have v := b.1
  apply h
  unfold plane at x y z ⊢;bv_decide

theorem stripePlane77 (p : Valid F) (a : localTo 7 X) (b : localTo 7 Y) (h : InPlane F X Y) :
    77 ≤ F.length := by
  have s : Seven F := by
    intro i z m
    rcases h i z m with y|y|y|y <;> rw [y]
    · exact (Ripple.oneSpace 7).zero
    · exact a
    · exact b
    exact (Ripple.oneSpace 7).add a b
  apply Nat.le_of_not_gt;intro l
  exact noThree (Flat.ofImports p s h) (rankThree p (by omega) s)

/-- Under the stripe-seven condition a counterexample of size 76
has three independent *entry signals*. -/
theorem threeEntries (p : Valid F) (l : F.length ≤ 76) (s : Seven F) :
    ∃ r t w, ∃ a ∈ arrivals F r, ∃ b ∈ arrivals F t, ∃ c ∈ arrivals F w,
      signal F a ≠ signal F b ∧ ¬plane (signal F a) (signal F b) (signal F c) := by
  obtain ⟨A,B,C,a,b,c,n,d⟩ := rankThree p l s
  have k (x) (f : Foreign F x) : ∃ r, ∃ t ∈ arrivals F r, signal F t = x := by
    obtain ⟨v,r,y,m,h⟩ := f
    have u := singleRaw p m (onStage p ((sevenIff p).mp s) m)
    refine ⟨r,y,m,?_⟩
    unfold Portals.signal Flow.incoming
    rcases u with ⟨j,k⟩|⟨j,k⟩ <;> rcases h with o|o <;> bv_decide
  obtain ⟨r,j,u,rfl⟩ := k _ a
  obtain ⟨t,h,v,rfl⟩ := k _ b
  obtain ⟨w,m,y,rfl⟩ := k _ c
  exact ⟨r,t,w,j,u,h,v,m,y,n,d⟩
end SpanX

end
end MC.Cut.Strip.Fold
