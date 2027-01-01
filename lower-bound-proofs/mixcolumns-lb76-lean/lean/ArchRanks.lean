import ArchLine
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
theorem planeHasTwo (p : Valid F) (l : F.length ≤ 79) (z : InPlane F X Y) :
    2 ≤ (F.filter (zeroGate F X Y)).length := by
  apply Nat.le_of_not_gt;intro k
  obtain ⟨r,d,h⟩ := someArrival p (by omega)
  obtain ⟨st,g⟩ := fewFree p z (by omega) h
  have n0 : signal F d ≠ 0 := (arrival.mp h).2.2.2
  obtain ⟨i,v,li⟩ := laneStage p st n0
  have u : Global F i (signal F d) := ⟨p,st,v,li,n0,g⟩
  have := line80 u;omega

theorem another (p : Valid F) (l : F.length ≤ 79) (m : Foreign F X) :
    ∃ Y, Foreign F Y ∧ X ≠ Y := by
  apply Classical.byContradiction;intro no
  obtain ⟨x,⟨i,s,u⟩,_⟩ := foreignInfo p m
  have z : InPlane F X X := planeOf fun y h => .inr (.inl (Classical.byContradiction
    fun d => no ⟨y,h,Ne.symm d⟩))
  have g : Global F i X := by
    refine ⟨p,x,s,u,m.1,?_⟩
    intro i d h
    have n0 : signal F d ≠ 0 := (arrival.mp h).2.2.2
    rcases z _ _ h with e|e|e|e
    · contradiction
    · exact e
    · exact e
    exact (n0 (by simpa using e)).elim
  have := line80 g;omega

/-- Exactly two independent foreign operands, one on the reduction stripe. -/
def PairCase (F : List Gate) :=
  ∃ X Y w, Foreign F X ∧ Foreign F Y ∧ X ≠ Y ∧ localTo 7 X ∧ w ∈ positions ∧ localTo w Y ∧
    (∀ Z, Foreign F Z → plane X Y Z) ∧
    2 ≤ (F.filter (zeroGate F X Y)).length ∧
    (w ≠ 7 → 83 + (F.filter (zeroGate F X Y)).length ≤ F.length + price 7 (nib 7 X) ∧
      (F.length ≤ 77 → ¬dot 15 (nib 7 X))) ∧
    (w = 7 → 88 + (F.filter (zeroGate F X Y)).length ≤
      F.length + samePrice 7 (nib 7 X) (nib 7 Y))

theorem ranks (p : Valid F) (l : F.length ≤ 79) : Independent3 F ∨ PairCase F := by
  by_cases hi : Independent3 F
  · exact .inl hi
  obtain ⟨X,m,u⟩ := (rankOrSeven p l).resolve_left hi
  obtain ⟨Y,n,d⟩ := another p l m
  obtain ⟨x,_,_⟩ := foreignInfo p m
  obtain ⟨y,⟨w,b,v⟩,_⟩ := foreignInfo p n
  have z (Z) (g : Foreign F Z) : plane X Y Z :=
    Classical.byContradiction fun k => hi ⟨X,Y,Z,m,n,g,d,k⟩
  have a : 7 ∈ positions := by decide
  have k := planeHasTwo p l (planeOf z)
  refine .inr ⟨X,Y,w,m,n,d,u,b,v,z,k,?_,?_⟩
  · intro ne
    have r := planePrice p a b u v x y m.1 n.1 (Ne.symm ne) (planeOf z)
    rw [show price w (nib w Y) = 5 by rw [price,if_neg ne]] at r
    refine ⟨by omega,?_⟩
    intro h odd
    rw [price,if_pos rfl,if_pos odd] at r
    omega
  intro eq;subst w
  exact sharedPrice p a u v x y m.1 n.1 d (planeOf z)
end Bridge

end
end MC.Cut.Strip.Fold
