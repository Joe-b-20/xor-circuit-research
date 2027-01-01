import SpanFloor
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
def Cross (F : List Gate) (X Y : Mask) (w : Nat) :=
  Foreign F X ∧ Foreign F Y ∧ X ≠ Y ∧ localTo 7 X ∧ w ∈ positions ∧ w ≠ 7 ∧ localTo w Y ∧
    Flat F X Y ∧ ¬dot 15 (nib 7 X) ∧
    2 ≤ (F.filter (zeroGate F X Y)).length ∧ (F.filter (zeroGate F X Y)).length ≤ 4

theorem crossOrThree (p : Valid F) (l : F.length ≤ 76) (c : routedCost F ≤ 93) :
    Independent3 F ∨ ∃ X Y w, Cross F X Y w := by
  rcases ranks p (by omega) with j|⟨X,Y,w,a,b,d,u,s,v,h,k,t,_⟩
  · exact .inl j
  have ne : w ≠ 7 := by
    intro eq;subst w
    have z : Two F X Y := ⟨p,a,b,d,u,v,h⟩
    have := (two76 z l).1;omega
  obtain ⟨e,f⟩ := t ne
  exact .inr ⟨X,Y,w,a,b,d,u,s,ne,v,h,f (by omega),k,by have := priceUpper 7 (nib 7 X);omega⟩

theorem apartZero (a : t ∈ positions) (b : w ∈ positions) (h : t ≠ w)
    (u : localTo t x) (v : localTo w x) : x = 0 := by
  have y := stripeApart a b h
  unfold localTo at u v;bv_decide

theorem Cross.noTri (q : Cross F X Y w) (s : Nat) : ¬Bridge.Triangle F s := by
  obtain ⟨a,b,_,u,v,n,d,h,_⟩ := q
  rintro ⟨_,⟨j,m,k⟩,_,o,z,t,e,l⟩
  have r := planeOf h
  have f (g) (w : g ∈ arrivals F s) :
      signal F g = if j = 7 then X else Y := by
    have g1 := k g w
    have z : signal F g ≠ 0 := (arrival.mp w).2.2.2
    split
    next J =>
      subst j
      rcases r s g w with y|y|y|y
      · contradiction
      · exact y
      · rw [y] at g1;exact (b.1 (apartZero v m n d g1)).elim
      have E : localTo 7 Y := by
        have K := (Ripple.oneSpace 7).add g1 u
        rwa [show signal F g ^^^ X = Y by bv_decide] at K
      exact (b.1 (apartZero v m n d E)).elim
    next J =>
      have y : signal F g &&& stripe 7 = 0 := by
        have A := stripeApart m (by decide : 7 ∈ positions) J
        unfold localTo at g1;bv_decide
      have B := stripeApart v (by decide : 7 ∈ positions) n
      rcases r s g w with c|c|c|c
      · contradiction
      · rw [c] at g1;exact (a.1 (apartZero m (by decide) J g1 u)).elim
      · exact c
      apply (a.1 _).elim
      unfold localTo at d u;bv_decide
  have h1 := f o (by simp [e])
  have h2 := f z (by simp [e])
  have h3 : signal F t ≠ 0 := (arrival.mp (show t ∈ arrivals F s by simp [e])).2.2.2
  exact h3 (by rw [h1,h2] at l;simpa using l)

def Remaining (F : List Gate) :=
  ∃ r s, At93 F r s ∧ ∃ t X, Band F r t X ∧ ¬Forked F r ∧
    (DoubleEntry F s ∨ (t ≠ 7 ∧ LastOnly F s t X ∧ (arrivals F s).length ≤ 2))

theorem reduced93 (p : Valid F) (l : F.length ≤ 76) (c : routedCost F ≤ 93) :
    Independent3 F ∨ ((∃ X Y w, Cross F X Y w) ∧ Remaining F) := by
  rcases crossOrThree p l c with h|⟨A,B,w,h⟩
  · exact .inl h
  obtain ⟨_,_,_,_,r,s,b,t,X,u,nf,d⟩ := boundary93 p (by omega) c
  refine .inr ⟨⟨_,_,_,h⟩,r,s,b,t,X,u,nf,?_⟩
  rcases d with m|k|y
  · exact .inl m
  · exact (h.noTri _ k).elim
  have v := y
  obtain ⟨Y,g,_,_,_,_,f⟩ := v
  have n : t ≠ 7 := by
    intro e;subst t
    have z : Seven F := by
      intro r a m
      rcases b.cover _ (affectedOf p m) with k|k
      · rw [k] at m;rw [u.imports _ m];exact u.lane
      rw [k] at m;rw [g.imports _ m];exact g.lane
    have := floor77 p z c;omega
  exact .inr ⟨n,y,by have := uniformCount p g;have := (f n).2;omega⟩
end SpanX

end
end MC.Cut.Strip.Fold
