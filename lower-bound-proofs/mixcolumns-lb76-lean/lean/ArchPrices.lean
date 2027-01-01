import ArchPressure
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
theorem keepPair (b : Build F P) (s : i ∈ positions)
    (a : x &&& stripe i = x) (c : y &&& stripe i = y) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧ y ∈ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  obtain ⟨h,l,u,v⟩ := jointCheck i s (nib i x) (nib i y)
  rw [spreadEq s a] at u
  rw [spreadEq s c] at v
  have e : (0:Mask)::inputs ⊆ top P := fun _ m =>
    List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun n => (stageInfo b.fr).1 n)
  obtain ⟨Q,d,inc,o,f⟩ := runList b e h
  exact ⟨Q,d,inc,o (List.contains_iff_mem.mp u),o (List.contains_iff_mem.mp v),by omega⟩
theorem keepBoth (b : Build F P) (n : I.length ≤ 2) (u : Together I) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  obtain ⟨i,s,v⟩ := u
  have e : ∃ x y : Mask, I ⊆ [x,y] ∧ x &&& stripe i = x ∧ y &&& stripe i = y := by
    revert n v
    match I with
    | [] => intro n v;exact ⟨0,0,by simp⟩
    | [x] => intro n v;exact ⟨x,x,by simp, v x (by simp), v x (by simp)⟩
    | [x,y] => intro n v;exact ⟨x,y,List.Subset.refl _,v x (by simp),v y (by simp)⟩
    | _::_::_::_ => intro n; simp at n
  obtain ⟨x,y,l,h,k⟩ := e
  obtain ⟨Q,d,inc,a,c,w⟩ := keepPair b s h k
  have q : [x,y] ⊆ top Q := by simp [a,c]
  exact ⟨Q,d,inc,l.trans q,w⟩
theorem cheap (b : Build F P) (s : i ∈ positions) (h : localTo i x)
    (k : x = stripe i → Useful (top P) i) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 2 := by
  have l : (0:Mask)::inputs ⊆ top P :=
    fun _ h => List.mem_cons.mpr ((List.mem_cons.mp h).imp_right
      fun m => (stageInfo b.fr).1 m)
  by_cases eq : x = stripe i
  · obtain ⟨y,m,h,e⟩ := k eq
    have table : ∀ j ∈ positions, ∀ u : Nib, spread j u ∉ (0:Mask)::inputs →
        let G := combine (spread j u :: atoms j (u ^^^ 15))
        let I := spread j u :: (0:Mask) :: inputs
        readyList I G ∧ (G.map val ++ I).contains (stripe j) ∧ G.length ≤ 2 := by
      native_decide
    have z := table i s (nib i y)
    rw [spreadEq s h] at z
    obtain ⟨w,v,n⟩ := z e
    obtain ⟨Q,d,inc,o,f⟩ := runList b (List.cons_subset.mpr ⟨m,l⟩) w
    rw [eq];exact ⟨Q,d,inc,o (List.contains_iff_mem.mp v),by omega⟩
  have table : ∀ j ∈ positions, ∀ u : Nib,
      let G := combine (atoms j u)
      readyList (0::inputs) G ∧ (G.map val ++ (0::inputs)).contains (spread j u) ∧
      G.length ≤ 3 ∧ (spread j u ≠ stripe j → G.length ≤ 2) := by native_decide
  obtain ⟨w,m,_,j⟩ := table i s (nib i x)
  rw [spreadEq s h] at m j
  obtain ⟨Q,d,inc,o,f⟩ := runList b l w
  exact ⟨Q,d,inc,o (List.contains_iff_mem.mp m),by have := j eq;omega⟩

theorem fiveForTwo (b : Build F P) (d : w = 1 ∨ w = 2)
    (n : I.length ≤ 2) (l : ∀ x ∈ I, localTo 1 x ∨ localTo 2 x)
    (t : stripe w ∈ I → Useful (top P) w) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  by_cases u : Together I
  · obtain ⟨Q,c,i,g,h⟩ := keepBoth b n u
    exact ⟨Q,c,i,g,by omega⟩
  have pair : ∃ x y, x ∈ I ∧ I ⊆ [x,y] ∧ localTo w x ∧ singleLane y := by
    revert n l u
    match I with
    | [] => exact fun _ _ z => (z ⟨1,by decide,by simp⟩).elim
    | [x] =>
      intro _ h z
      rcases h x (by simp) with k|k
      · exact (z ⟨1,by decide,by simpa [localTo] using k⟩).elim
      exact (z ⟨2,by decide,by simpa [localTo] using k⟩).elim
    | [x,y] =>
      intro _ h z
      rcases h x (by simp) with k|k <;> rcases h y (by simp) with m|m
      · exact (z ⟨1,by decide,by simp [show x &&& stripe 1 = x from k,show y &&& stripe 1 = y from m]⟩).elim
      · rcases d with rfl|rfl
        · exact ⟨x,y,by simp,List.Subset.refl _,k,laneOf (by decide : 2 ∈ positions) m⟩
        exact ⟨y,x,by simp,by simp,m,laneOf (by decide : 1 ∈ positions) k⟩
      · rcases d with rfl|rfl
        · exact ⟨y,x,by simp,by simp,m,laneOf (by decide : 2 ∈ positions) k⟩
        exact ⟨x,y,by simp,List.Subset.refl _,k,laneOf (by decide : 1 ∈ positions) m⟩
      exact (z ⟨2,by decide,by simp [show x &&& stripe 2 = x from k,show y &&& stripe 2 = y from m]⟩).elim
    | _::_::_::_ => intro n;simp at n
  obtain ⟨x,y,m,g,h,k⟩ := pair
  have j : w ∈ positions := by rcases d with rfl|rfl <;> decide
  obtain ⟨Q,c,a,m,r⟩ := cheap b j h (fun eq => t (eq ▸ m))
  obtain ⟨R,z,o,j,u⟩ := supplyOne c k
  exact ⟨R,z,a.trans o,g.trans (by simp [o m,j]),by omega⟩
end Bridge

end
end MC.Cut.Strip.Fold
