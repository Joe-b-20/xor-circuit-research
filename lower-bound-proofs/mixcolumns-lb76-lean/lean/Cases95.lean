import Allocation
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 4000000
noncomputable section
variable {F : List Gate}

def support76 : List (List Nat) :=
  [[0,2,3],[0,2,7],[0,3,5],[0,3,6],[0,3,7],[0,5,6],[0,5,7],[0,6,7],
   [2,3,5],[3,5,6],[3,6,7]]
def support77 : List (List Nat) :=
  [[0,2,3],[0,2,7],[2,3,5],[2,3,7]]
def matchesSet (D : List Nat) (L : List (List Nat)) : Prop :=
  ∃ C ∈ L, D ⊆ C ∧ C ⊆ D
instance (D : List Nat) (L : List (List Nat)) : Decidable (matchesSet D L) := by
  unfold matchesSet;infer_instance

theorem excluded (p : Valid F) (l : F.length ≤ 77) :
    ¬affected F ⊆ [2,3,6] ∧ ¬affected F ⊆ [0,2,5] ∧ ¬affected F ⊆ [0,2,6] :=
  ⟨fun a => by have := last36 p a;omega,fun a => by have := tight025 p a;omega,
   fun a => by have := tight026 p a;omega⟩

private theorem threeSet (n : (affected F).length = 3) :
    ∃ r ∈ blocks, ∃ s ∈ blocks, ∃ k ∈ blocks, affected F = [r,s,k] ∧ [r,s,k].Nodup := by
  have d : (affected F).Nodup := (show blocks.Nodup by decide).filter _
  have a : affected F ⊆ blocks := fun _ m => (List.mem_filter.mp m).1
  match h : affected F with
  | [r,s,k] =>
    rw [h] at d a
    exact ⟨r,a (by simp),s,a (by simp),k,a (by simp),rfl,d⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at n

theorem narrow76 (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3) :
    matchesSet (affected F) support76 := by
  have table : ∀ i ∈ blocks, ∀ j ∈ blocks, ∀ k ∈ blocks, [i,j,k].Nodup →
      (0 ∈ [i,j,k] ∨ 3 ∈ [i,j,k]) →
      ¬[i,j,k] ⊆ [2,3,6] ∧ ¬[i,j,k] ⊆ [0,2,5] ∧ ¬[i,j,k] ⊆ [0,2,6] →
      ¬[i,j,k] ⊆ [2,3,7] → ¬[i,j,k] ⊆ [3,5,7] → matchesSet [i,j,k] support76 := by native_decide
  obtain ⟨i,a,j,b,k,d,e,nd⟩ := threeSet n
  have t := mustCross p (by omega)
  have u := excluded p (by omega)
  rw [e] at t u ⊢
  apply table i a j b k d nd t u
  · intro w;rw [←e] at w;have := class237 p w;omega
  intro w;rw [←e] at w;have := class357 p w;omega

theorem narrow77 (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94) :
    matchesSet (affected F) support77 := by
  have table : ∀ i ∈ blocks, ∀ j ∈ blocks, ∀ k ∈ blocks, [i,j,k].Nodup →
      (0 ∈ [i,j,k] ∨ 3 ∈ [i,j,k]) →
      ¬[i,j,k] ⊆ [2,3,6] ∧ ¬[i,j,k] ⊆ [0,2,5] ∧ ¬[i,j,k] ⊆ [0,2,6] →
      2 ∈ [i,j,k] → matchesSet [i,j,k] support77 := by native_decide
  obtain ⟨n,_,_,X,f,_⟩ := bound94 p l c
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F 2).length by rw [f.count];decide)
  have y := history94.affectedOf p m
  obtain ⟨i,a,j,b,k,d,e,nd⟩ := threeSet n
  have t := mustCross p (by omega)
  have u := excluded p l
  rw [e] at t u y ⊢
  exact table i a j b k d nd t u y

end
end MC.Cut.Strip.Fold.Triad.Physical
