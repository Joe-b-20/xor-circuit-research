import ArchUniform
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
theorem noFull (s : i ∈ positions) (c : globalCost false f = 5)
    (v : dot f (nib i Y)) : project i Y f x ≠ stripe i := by
  have a := (show ∀ f : Nib, globalCost false f = 5 → dot f 15 by native_decide) _ c
  have b := (show ∀ i ∈ positions, nib i (stripe i) = 15 by native_decide) i s
  have d : dot f (nib i (project i Y f x)) = false := by
    unfold project
    split
    next k => rw [(dotAdd f i).add x Y,k,v];rfl
    next k => simp [k]
  intro eq;rw [eq,b,a] at d;contradiction

theorem projected (z : Rich F) (s : w ∈ positions) (a : Build [] P)
    (img : Images F P (project w Y f)) (hit : dot f (nib w Y)) (c : globalCost false f = 5)
    (n : I.length ≤ 2) (l : ∀ x ∈ I.map (project w Y f), localTo 1 x ∨ localTo 2 x) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ I.map (project w Y f) ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  obtain ⟨i,d,y,m,u,h⟩ := z
  apply fiveForTwo a d (by simpa using n) l
  intro v
  by_cases e : i = w
  · subst i
    obtain ⟨x,_,eq⟩ := List.mem_map.mp v
    exact (noFull s c hit eq).elim
  have g : i ∈ positions := by rcases d with rfl|rfl <;> decide
  have k := img y m
  rw [project,otherNib g s e u,if_neg (by simp [dot])] at k
  exact ⟨y,k,u,h⟩

end Bridge

end
end MC.Cut.Strip.Fold
