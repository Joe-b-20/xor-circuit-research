import RelayDirect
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
variable {w : Nat} {X Y : Mask}
open Classical

/-- A stripe-local projection commutes with each visibility window. -/
theorem commutes (a : t ∈ positions) (l : localTo t T) (f : Nib)
    (s : i ∈ positions) (x : Mask) :
    seeAt i (project t T f x) = project t T f (seeAt i x) := by
  by_cases e : Portals.view i t
  · have eq := (viewLaw s a l).trans (if_pos e)
    have y := (show ∀ i ∈ positions, ∀ t ∈ positions, Portals.view i t →
      Lens.window i &&& stripe t = stripe t by native_decide) _ s _ a e
    have h : nib t (x ^^^ seeAt i x) = 0 := nibEmpty a (by unfold seeAt;bv_decide)
    rw [nibXor] at h
    have v : nib t (seeAt i x) = nib t x := by bv_decide
    unfold project;rw [v];split <;> unfold seeAt at eq ⊢ <;> bv_decide
  have z := (viewLaw s a l).trans (if_neg e)
  unfold project;rw [touch s a e,if_neg (show ¬dot f 0 by simp [dot])]
  split <;> unfold seeAt at z ⊢ <;> bv_decide

structure Hybrid (F : List Gate) (r t s w : Nat) (X Y : Mask) (f : Nib) : Prop where
  ok : Valid F
  left : Band F r t X
  right : Band F s w Y
  cover : ∀ i ∈ affected F, i = r ∨ i = s
  off : Hidden r t
  distinct : t ≠ w
  hit : dot f (nib w Y)

theorem Hybrid.zone (q : Hybrid F r t s w X Y f) : District F r t := q.left.dist q.ok q.off
theorem Hybrid.zero (q : Hybrid F r t s w X Y f) : project w Y f Y = 0 := by
  simp [project,q.hit]

theorem Hybrid.clear (q : Hybrid F r t s w X Y f) (a : i ∈ positions) (k : block i ≠ r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (project w Y f x) = project w Y f x := by
  rw [commutes q.right.pos q.right.lane f a]
  by_cases l : seeAt i x = x
  · rw [l]
  have h := (q.cover _ (known q.ok a m n u l)).resolve_left k
  have v := congrArg (project w Y f) (bandGap q.ok q.right m n a h u l)
  unfold Flow.rest at v;rw [add,q.zero] at v;bv_decide

theorem Hybrid.same (q : Hybrid F r t s w X Y f) (a : i ∈ positions) (k : block i = r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (project w Y f x) = project w Y f (erase t x) ∧
      (seeAt i (project w Y f x) = project w Y f x ↔ erase t x = x) := by
  have h := q.zone.mask a k m n u
  rw [commutes q.right.pos q.right.lane f a,←h]
  refine ⟨rfl,?_,fun e => by rw [e]⟩
  intro e
  by_cases v : seeAt i x = x
  · exact v
  have z := congrArg (project w Y f) (bandGap q.ok q.left m n a k u v)
  have y : project w Y f X = X := by
    simp [project,otherNib q.left.pos q.right.pos q.distinct q.left.lane,dot]
  unfold Flow.rest at z;rw [add,e,y] at z
  exact (q.left.ne (by bv_decide)).elim

theorem Hybrid.align (q : Hybrid F r t s w X Y f) : Aligned F (project w Y f) := by
  intro x m n i a j b u v e
  by_cases k : block i = r
  · exact (q.same a k m n u).1.trans (q.same b (e.symm.trans k) m n v).1.symm
  exact (q.clear a k m n u).trans (q.clear b (fun z => k (e.trans z)) m n v).symm

theorem Hybrid.edge (q : Hybrid F r t s w X Y f) (nf : ¬Forked F r)
    (l : (targets F r t).map (project w Y f) ⊆ top P) : Border F (project w Y f) P := by
  intro g m n i u x d y a z
  by_cases k : block i = r
  · exact endEdge q.zone nf (fun _ s k _ => q.same s k)
      (fun _ w => l (List.mem_map_of_mem w)) m n u k d y a z
  obtain ⟨o,v⟩ := q.ok.closed _ m _ u.1 u.2.1
  have usedX : usedAt F i x := by rcases d with rfl|rfl <;> assumption
  have mx : x ∈ wires F := by rcases d with rfl|rfl;exact (parents q.ok m).1;exact (parents q.ok m).2
  exact (z (q.clear u.1 k mx y usedX)).elim

theorem Hybrid.lanes (q : Hybrid F 2 7 s w X Y f) (m : x ∈ (targets F 2 7).map (project w Y f)) :
    localTo 1 x ∨ localTo 2 x := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,u,n,i,a,e,l,rfl,_,j,v,d,g⟩ := originTarget q.zone h
  rw [←commutes q.right.pos q.right.lane f a]
  have z := q.clear v d u n g
  have k := geometry (r:=2) (t:=7) (.inr ⟨rfl,rfl⟩) a e v d
  change _ ∨ _ &&& stripe 2 = _ at k
  unfold seeAt at z;unfold localTo seeAt;bv_decide

end
end MC.Cut.Strip.Fold
