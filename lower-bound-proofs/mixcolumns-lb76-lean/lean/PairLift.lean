import PairTiles
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}

theorem trimAny (w : containsAll J Q)
    (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ J) :
    ∃ B D, Factor (J.map fun x => x &&& mask j) (side (col j))
      (lift (mask j) (distort ρ (col j))) B D ∧
      (primary B).Nodup ∧ D.length + B.length ≤ Q.length + 4 := by
  obtain ⟨A,E,f,_,d⟩ := changedFactor w out
  have g : Factor (J.map fun x => x &&& mask j) (side (col j))
      (lift (mask j) (distort ρ (col j))) (lift (mask j) A) E := by
    refine ⟨fun i => by rw [pullLift,pullLift,f.mat],?_,f.run,?_⟩
    · intro x m
      obtain ⟨p,u,rfl⟩ := List.mem_map.mp m
      obtain ⟨w,v,rfl⟩ := List.mem_map.mp u
      exact List.mem_map.mpr ⟨w.1,f.src (List.mem_map_of_mem (f:=Prod.fst) v),rfl⟩
    · rw [side,lift,List.map_map];exact f.out
  obtain ⟨B,D,h,n,b⟩ := unique g
  rw [lift,List.length_map] at b
  exact ⟨B,D,h,n,by omega⟩

theorem afterLift (h : j ∈ positions) (q : dropHigh j) (e : t = j ∨ t = prev j)
    (f : ∀ n, pull (lift (mask j) (distort ρ (col j))) n = pull B n) (a : Err ρ j t u) :
    ∃ v, mat (tile t j B) = add u v (MC.Cut.view t j (col j)) := by
  obtain ⟨v,k⟩ := changeView t j _ a
  refine ⟨v,?_⟩
  have b : ∀ j ∈ positions, dropHigh j → ∀ t ∈ [j,prev j],
      (mask j).getLsbD t ∧ (mask j).getLsbD (t+8) ∧ (mask j).getLsbD (t+16) ∧
      (mask j).getLsbD (t+24) := by native_decide
  obtain ⟨b0,b1,b2,b3⟩ := b j h q t (by simpa using e)
  rw [see,← k];unfold MC.Cut.view
  rw [←f,←f,←f,←f,pullLift,pullLift,pullLift,pullLift,if_pos b0,if_pos b1,if_pos b2,if_pos b3]

theorem hubTrial : ∀ x y : Nib, certified (fun _ _ => 0) 2 (add x y nextBit) := by native_decide

def hit (x : Nib) := if x = 0 then 0 else 1

theorem hub (s : t ∈ positions) (d : (primary B).Nodup)
    (p : ∀ x ∈ primary B, Pure x) {l r : Dict} (c : cover l r (tile t j B))
    (m : mat (tile t j B) = add u v nextBit) :
    3 ≤ (tile t j B).length + hit u := by
  by_cases a : u = 0
  · rw [a] at m
    have z : add 0 v nextBit = nextBit := by simp [add]
    rw [z] at m
    have := sound testHub (fun _ _ _ _ _ _ => Nat.le_refl _) m
      (MC.Cut.nonzero _ _ _) (MC.Cut.distinct s d p) c
    omega
  have := sound (hubTrial u v) (fun _ _ _ _ _ _ => Nat.le_refl _) m
    (MC.Cut.nonzero _ _ _) (MC.Cut.distinct s d p) c
  rw [hit,if_neg a];omega

end
end MC.Cut.Strip.RankEdit.Pair
