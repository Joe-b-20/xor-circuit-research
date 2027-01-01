import StripRoute
import Contact
import Innovations

namespace MC.Peel
open MC.Innovations MC.Reverse
set_option maxHeartbeats 3000000
variable {x y C : Mask} {U V K : List Mask}

def projection (C x : Mask) := x &&& C

theorem generator (m : x ∈ U) : x ∈ sums U := by
  induction U with
  | nil => simp at m
  | cons a L ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp m with rfl|m
    · exact .inr (List.mem_map.mpr ⟨0,zero L,BitVec.xor_zero⟩)
    exact .inl (ih m)

theorem projectSpan (C : Mask) (m : x ∈ sums K) :
    projection C x ∈ sums (K.map (projection C)) := by
  induction K generalizing x with
  | nil => simp [sums] at m;simp [sums,m,projection]
  | cons a L ih =>
    rw [List.map_cons,sums]
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append.mpr (.inl (ih m))
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih u,by unfold projection; bv_decide⟩))

theorem liftSpan (m : y ∈ sums (K.map (projection C))) :
    ∃ x ∈ sums K, projection C x = y := by
  induction K generalizing y with
  | nil => simp [sums] at m;exact ⟨_,zero _,by simp [m,projection]⟩
  | cons a L ih =>
    rw [List.map_cons,sums] at m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨x,u,q⟩ := ih m
      exact ⟨x,List.mem_append.mpr (.inl u),q⟩
    obtain ⟨z,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨x,v,rfl⟩ := ih u
    exact ⟨a ^^^ x,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,v,rfl⟩)),by unfold projection; bv_decide⟩

private theorem atZero (m : x ∈ sums K) (h : ∀ z ∈ K, projection C z = 0) :
    projection C x = 0 := by
  induction K generalizing x with
  | nil => simp [sums] at m;simp [m,projection]
  | cons a L ih =>
    have t := h a List.mem_cons_self
    have r := fun {x} (n : x ∈ sums L) => ih n (fun y m => h y (List.mem_cons_of_mem a m))
    rcases List.mem_append.mp m with m|m
    · exact r m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    have := r u
    unfold projection at *; bv_decide

/-- Independent vectors in the kernel can be added to lifts of independent image vectors. -/
private theorem stack (u : (sums U).Nodup) (us : U ⊆ sums K)
    (uz : ∀ x ∈ U, projection C x = 0) (v : (sums V).Nodup)
    (vs : V ⊆ sums (K.map (projection C))) :
    ∃ W : List Mask, W.length = U.length + V.length ∧ W ⊆ sums K ∧
      (sums W).Nodup ∧ (∀ x ∈ sums W, projection C x ∈ sums V) := by
  induction V with
  | nil =>
    exact ⟨U,rfl,us,u,fun x m => (atZero m uz).symm ▸ zero _⟩
  | cons a L ih =>
    obtain ⟨t,_,dis⟩ := List.nodup_append.mp v
    have nn : a ∉ sums L := fun h => dis a h _ (List.mem_map.mpr ⟨0,zero _,BitVec.xor_zero⟩) rfl
    obtain ⟨s,z,sub,nd,proj⟩ := ih t (fun _ m => vs (List.mem_cons_of_mem _ m))
    obtain ⟨x,m,ex⟩ := liftSpan (vs List.mem_cons_self)
    refine ⟨x::s,by simp [z,Nat.add_assoc],List.cons_subset.mpr ⟨m,sub⟩,List.nodup_append.mpr
      ⟨nd,List.pairwise_map.mpr (List.Pairwise.imp (fun d e => d ((BitVec.xor_right_inj x).mp e)) nd),?_⟩,?_⟩
    · intro y hy b hb e
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
      have j := add (proj y hy) (proj z hz)
      have eq : projection C y ^^^ projection C z = a := by unfold projection at *;bv_decide
      exact nn (eq ▸ j)
    intro b hb
    apply List.mem_append.mpr
    rcases List.mem_append.mp hb with h|h
    · exact .inl (proj b h)
    obtain ⟨y,w,rfl⟩ := List.mem_map.mp h
    exact .inr (List.mem_map.mpr ⟨_,proj y w,by unfold projection at *;bv_decide⟩)

theorem doubleRank (u : (sums U).Nodup) (us : U ⊆ sums K)
    (uz : ∀ x ∈ U, projection C x = 0) (v : (sums V).Nodup)
    (vs : V ⊆ sums (K.map (projection C))) : U.length + V.length ≤ K.length := by
  obtain ⟨W,z,s,nd,_⟩ := stack u us uz v vs
  have := subLen (ys:=sums K) nd (fun _ m => (included (L:=W) (fun _ i => s i)) m)
  rw [sumsize,sumsize,z] at this
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
end MC.Peel
