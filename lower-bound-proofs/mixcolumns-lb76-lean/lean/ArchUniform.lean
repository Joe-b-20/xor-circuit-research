import ArchSame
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

/-- A block may import the same mask any number of times. -/
structure Uniform (F : List Gate) (s w : Nat) (Y : Mask) : Prop where
  pos : w ∈ positions
  lane : localTo w Y
  st : Y ∈ stage F
  ne : Y ≠ 0
  imports : ∀ a ∈ arrivals F s, signal F a = Y

theorem uniformGap (p : Valid F) (b : Uniform F s w Y) (m : x ∈ wires F) (n : x ∉ stage F)
    (a : i ∈ positions) (k : block i = s) (u : usedAt F i x) (v : seeAt i x ≠ x) :
    Flow.rest i x = Y := by
  have h : EitherZero Y (Flow.rest i x) :=
    Portals.span p (r:=s) (D:=EitherZero Y) ⟨.inl rfl,fun h k => xorClosed h k⟩
      (fun _ a => .inr (b.imports _ a)) _ a k _ m u n
  exact h.resolve_left (by unfold Flow.rest;bv_decide)

theorem uniformCount (p : Valid F) (b : Uniform F s w Y) :
    (arrivals F s).length ≤ (chargedArms F Y).length := by
  have k : Ripple.InStripe F s w := fun a m => by rw [b.imports _ m];exact b.lane
  have nd : ((arrivals F s).map Prod.snd).Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p b.pos k h n y)
  rw [←List.length_map (f:=Prod.snd)]
  apply subLen nd
  intro g m
  obtain ⟨a,y,rfl⟩ := List.mem_map.mp m
  rw [←b.imports _ y]
  exact readsSignal p y (by rw [b.imports _ y];exact b.st)
structure Mixed (F : List Gate) (r t s w : Nat) (X Y : Mask) (f : Nib) : Prop where
  ok : Valid F
  left : Band F r t X
  right : Uniform F s w Y
  cover : ∀ i ∈ affected F, i = r ∨ i = s
  off : Hidden r t
  distinct : t ≠ w
  hit : dot f (nib w Y)

theorem Mixed.zone (q : Mixed F r t s w X Y f) : District F r t := q.left.dist q.ok q.off
theorem Mixed.zero (q : Mixed F r t s w X Y f) : project w Y f Y = 0 := by
  simp [project,q.hit]

theorem Mixed.clear (q : Mixed F r t s w X Y f) (a : i ∈ positions) (k : block i ≠ r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (project w Y f x) = project w Y f x := by
  rw [commutes q.right.pos q.right.lane f a]
  by_cases l : seeAt i x = x
  · rw [l]
  have h := (q.cover _ (known q.ok a m n u l)).resolve_left k
  have v := congrArg (project w Y f) (uniformGap q.ok q.right m n a h u l)
  unfold Flow.rest at v;rw [add,q.zero] at v;bv_decide

theorem Mixed.same (q : Mixed F r t s w X Y f) (a : i ∈ positions) (k : block i = r)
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

theorem Mixed.align (q : Mixed F r t s w X Y f) : Aligned F (project w Y f) := by
  intro x m n i a j b u v e
  by_cases k : block i = r
  · exact (q.same a k m n u).1.trans (q.same b (e.symm.trans k) m n v).1.symm
  exact (q.clear a k m n u).trans (q.clear b (fun z => k (e.trans z)) m n v).symm

theorem Mixed.edge (q : Mixed F r t s w X Y f) (nf : ¬Forked F r)
    (l : (targets F r t).map (project w Y f) ⊆ top P) : Border F (project w Y f) P := by
  intro g m n i u x d y a z
  by_cases k : block i = r
  · exact endEdge q.zone nf (fun _ s k _ => q.same s k)
      (fun _ w => l (List.mem_map_of_mem w)) m n u k d y a z
  obtain ⟨o,v⟩ := q.ok.closed _ m _ u.1 u.2.1
  have usedX : usedAt F i x := by rcases d with rfl|rfl <;> assumption
  have mx : x ∈ wires F := by rcases d with rfl|rfl;exact (parents q.ok m).1;exact (parents q.ok m).2
  exact (z (q.clear u.1 k mx y usedX)).elim

theorem Mixed.lanes (q : Mixed F 2 7 s w X Y f) (m : x ∈ (targets F 2 7).map (project w Y f)) :
    localTo 1 x ∨ localTo 2 x := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,u,n,i,a,e,l,rfl,_,j,v,d,g⟩ := originTarget q.zone h
  rw [←commutes q.right.pos q.right.lane f a]
  have z := q.clear v d u n g
  have k := geometry (r:=2) (t:=7) (.inr ⟨rfl,rfl⟩) a e v d
  change _ ∨ _ &&& stripe 2 = _ at k
  unfold seeAt at z;unfold localTo seeAt;bv_decide
theorem Mixed.discount (q : Mixed F r t s w X Y f) :
    (chargedArms F Y).length ≤ (F.filter (freeMap F (project w Y f))).length := by
  apply subLen ((gatesND q.ok.fr).filter _)
  intro g m
  obtain ⟨l,v⟩ := List.mem_filter.mp m
  obtain ⟨n,h⟩ := of_decide_eq_true v
  refine List.mem_filter.mpr ⟨l,decide_eq_true ⟨n,?_⟩⟩
  rcases h with e|e
  · left;rw [e,q.zero]
  right;left;rw [e,q.zero]

end Bridge

end
end MC.Cut.Strip.Fold
