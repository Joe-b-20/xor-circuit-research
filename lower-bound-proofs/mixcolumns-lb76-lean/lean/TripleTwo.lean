import TriplePair
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h k : Gate} {X Y Z : Mask} {ρ : Mask → Mask}
variable {i j t r : Nat} {a d : Spot} {x y : Mask} {I : Word}
variable {s u : Nat} {P Q : Bundle.Plan} {L : List Nat} {n : Nat}

namespace ReaderCount

/-- Projection may remove a useful stage mask, but on a selected stripe
the all-ones request is impossible. -/
theorem price (rich : Rich F) (q : Drop.Batch F L ρ n) (b : Build [] P)
    (img : Images F P ρ) (num : I.length ≤ 2)
    (l : ∀ x ∈ I.map ρ, localTo 1 x ∨ localTo 2 x) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ I.map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  obtain ⟨i,d,y,m,v,z⟩ := rich
  apply fiveForTwo b d (by simpa using num) l
  intro h
  have s : i ∈ positions := by rcases d with rfl|rfl <;> decide
  by_cases j : i ∈ L
  · have t : i + 1 ∈ positions := by rcases d with rfl|rfl <;> decide
    obtain ⟨x,_,e⟩ := List.mem_map.mp h
    have see (x) : seeAt i (seeAt (i+1) x) = x &&& stripe i := by
      have a : Lens.window i &&& Lens.window (i+1) = stripe i := by
        rcases d with rfl|rfl <;> decide
      unfold seeAt;bv_decide
    apply (q.noFullOn _ s j (x &&& stripe i) (by unfold localTo;bv_decide) ?_).elim
    rw [←see,←q.lin.comm _ s,←q.lin.comm _ t,see,e];bv_decide
  have z1 := img _ m
  rw [q.outside _ s j _ v] at z1
  exact ⟨y,z1,v,z⟩

/-- One of two blocks hiding stripe-seven signals. The two blocks may
hide different values, so agreement is required only elsewhere. -/
structure DualSide (F : List Gate) (r s : Nat) (X Y : Mask) (ρ : Mask → Mask) : Prop where
  bx : Fold.Band F r 7 X
  byy : Fold.Band F s 7 Y
  xy : X ≠ Y
  nf : ¬Forked F r
  q : District F r 7
  q' : District F s 7
  lin : Lin ρ
  fix : ∀ x, localTo 7 x → ρ x = x
  away : ∀ j, j ≠ r → j ≠ s → ∀ a ∈ arrivals F j, ρ (Portals.signal F a) = 0

theorem reveal (p : Valid F) (b : Fold.Band F r 7 X) (a : i ∈ positions)
    (e : block i = r) (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x)
    (h : seeAt i x ≠ x) : Flow.rest i x = X := by
  have l : Space (fun x => x = 0 ∨ x = X) :=
    ⟨.inl rfl,by intro x y r s;bv_decide⟩
  have v := Portals.span p l (fun a m => .inr (b.imports _ m)) _ a e _ m u n
  exact v.resolve_left (by unfold Flow.rest;bv_decide)

theorem DualSide.part (b : DualSide F r s X Y ρ) (x : Mask) :
    ρ x ^^^ ρ (erase 7 x) = x &&& stripe 7 := by
  rw [←b.lin.linear,show x ^^^ erase 7 x = x &&& stripe 7 by unfold erase;bv_decide]
  exact b.fix _ (by unfold localTo;bv_decide)

theorem DualSide.move (b : DualSide F r s X Y ρ) (s : i ∈ positions)
    (e : block i = r) (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (ρ x) = ρ (erase 7 x) ∧ (seeAt i (ρ x) = ρ x ↔ erase 7 x = x) := by
  rw [b.lin.comm _ s,b.q.mask s e m n u]
  refine ⟨rfl,fun h => ?_,fun h => congrArg ρ h⟩
  have z := b.part x;unfold erase at *;bv_decide

theorem DualSide.region (b : DualSide F r s X Y ρ) (m : x ∈ (targets F r 7).map ρ) :
    (r = 2 → localTo 1 x ∨ localTo 2 x) ∧ (r = 5 → localTo 4 x) ∧ (r = 6 → localTo 6 x) := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,v,n,i,si,e,u,a,d,j,t,k,w⟩ := originTarget b.q mz
  have other : block j ≠ s := by
    intro f
    have a1 := b.q.mask si e v n u
    have a2 := b.q'.mask t f v n w
    have nz : erase 7 y ≠ y := fun q => d (a.trans (a1.trans q))
    have v1 := reveal b.q.ok b.bx si e v n u (fun q => nz (a1.symm.trans q))
    have v2 := reveal b.q.ok b.byy t f v n w (fun q => nz (a2.symm.trans q))
    apply b.xy
    unfold Flow.rest at v1 v2;bv_decide
  have l := b.lin.fit b.q.ok (b.away _ k other) t rfl v n w
  have h := (only7 b.q si e).1
  rw [←h]
  have g : Portals.view j 7 := by
    apply Classical.byContradiction;intro neg
    have inv := (show ∀ j ∈ positions, ¬Portals.view j 7 → Lens.window j &&& stripe 7 = 0
      by native_decide) _ t neg
    have sl : ρ (y &&& stripe 7) = y &&& stripe 7 := b.fix _ (by unfold localTo;bv_decide)
    have y1 := b.q.mask si e v n u
    have slice (x : Mask) : seeAt 0 (seeAt 7 x) = x &&& stripe 7 := by
      have masks : Lens.window 7 &&& Lens.window 0 = stripe 7 := by native_decide
      unfold seeAt;bv_decide
    have c := b.lin.comm 0 (by decide) (seeAt 7 y)
    rw [←b.lin.comm 7 (by decide),slice,slice,sl] at c
    have z1 : y &&& stripe 7 = 0 := by unfold seeAt at l;bv_decide
    apply d;rw [a,y1];unfold erase;bv_decide
  have law := (show ∀ i ∈ positions, ∀ j ∈ positions, Portals.view j 7 →
    (i = 2 → localTo 1 (Lens.window i &&& Lens.window j) ∨ localTo 2 (Lens.window i &&& Lens.window j)) ∧
    (i = 5 → localTo 4 (Lens.window i &&& Lens.window j)) ∧
    (i = 6 → localTo 6 (Lens.window i &&& Lens.window j)) by unfold localTo;native_decide) _ si _ t g
  rw [a,← b.lin.comm _ si]
  unfold localTo at law ⊢;unfold seeAt at l ⊢
  refine ⟨fun eq => ?_,fun eq => ?_,fun eq => ?_⟩
  · have := law.1 eq;bv_decide
  · have := law.2.1 eq;bv_decide
  have := law.2.2 eq;bv_decide

def richCap (r : Nat) := if r = 2 then 5 else 3

theorem DualSide.buy (a : DualSide F r s X Y ρ)
    (rich : Rich F) (q : Drop.Batch F L ρ n) (b : Build [] P) (img : Images F P ρ) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (targets F r 7).map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + richCap r := by
  have num := a.q.count a.nf
  rw [a.bx.count] at num
  by_cases e : r = 2
  · rw [richCap,if_pos e]
    exact price rich q b img num (fun _ m => (a.region m).1 e)
  rw [richCap,if_neg e]
  apply keepBoth b (by simpa using num)
  obtain ⟨d,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [a.bx.count];decide)
  have c := (only7 a.q (List.mem_filter.mp (arrival.mp m).2.1).1 (arrival.mp m).2.2.1).2
  rcases c.resolve_left e with y|y
  · exact ⟨4,by decide,fun _ m => (a.region m).2.1 y⟩
  exact ⟨6,by decide,fun _ m => (a.region m).2.2 y⟩

theorem DualSide.same (b : DualSide F r s X Y ρ) (d : DualSide F s r Y X ρ) : Aligned F ρ := by
  intro x m n i a j t u v e
  by_cases l : block i = r
  · exact (b.move a l m n u).1.trans (b.move t (e.symm.trans l) m n v).1.symm
  by_cases k : block i = s
  · exact (d.move a k m n u).1.trans (d.move t (e.symm.trans k) m n v).1.symm
  exact (b.lin.fit b.q.ok (b.away _ l k) a rfl m n u).trans
    (b.lin.fit b.q.ok (b.away _ l k) t e.symm m n v).symm

theorem DualSide.border (b : DualSide F r s X Y ρ) (d : DualSide F s r Y X ρ)
    (l : (targets F r 7).map ρ ⊆ top P) (w : (targets F s 7).map ρ ⊆ top P) : Border F ρ P := by
  intro g mg ng i u x e n a h
  by_cases k : block i = r
  · exact endEdge b.q b.nf (fun _ s t _ => b.move s t)
      (fun _ m => l (List.mem_map_of_mem m)) mg ng u k e n a h
  by_cases j : block i = s
  · exact endEdge d.q d.nf (fun _ s t _ => d.move s t)
      (fun _ m => w (List.mem_map_of_mem m)) mg ng u j e n a h
  obtain ⟨o,v⟩ := b.q.ok.closed _ mg _ u.1 u.2.1
  obtain ⟨t,y⟩ := parents b.q.ok mg
  exact (h (b.lin.fit b.q.ok (b.away _ k j) u.1 rfl (by rcases e with rfl|rfl <;> assumption)
    n (by rcases e with rfl|rfl <;> assumption))).elim

theorem bandDistrict (p : Valid F) (b : Fold.Band F r 7 X) : District F r 7 := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [b.count];decide)
  exact district p (fun _ h => by rw [b.imports _ h];exact b.lane) m

end ReaderCount

/-- Two distinct hidden signals on stripe seven together with one on an
ordinary stripe. The only surcharge arises at output block two. -/
theorem twoSeven (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F r 7 X) (byy : Fold.Band F s 7 Y) (rs : r ≠ s)
    (nf : ¬Forked F r) (ng : ¬Forked F s) (rich : Rich F)
    (us : u ∈ positions) (un : u ≠ 7) (lz : localTo u Z)
    (away : ∀ j, j ≠ r → j ≠ s → ∀ a ∈ arrivals F j, Portals.signal F a = Z)
    (rz : TwoReaders F Z) : Charge F (if r = 2 ∨ s = 2 then 11 else 9) := by
  have fz := ind.2.2.1
  obtain ⟨ρ,q,z,_⟩ := (Drop.batchNil p).addOne p us un (by simp) lz
    (RankEdit.Pair.present p fz) fz.1
  have far := q.outside 7 bx.pos (by simp [Ne.symm un])
  have left := ReaderCount.bandDistrict p bx
  have right := ReaderCount.bandDistrict p byy
  have same (j) (a : j ≠ r) (b : j ≠ s) (c) (m : c ∈ arrivals F j) :
      ρ (Portals.signal F c) = 0 := by rw [away _ a b _ m,z]
  have x : ReaderCount.DualSide F r s X Y ρ :=
    ⟨bx,byy,ind.2.2.2.1,nf,left,right,q.lin,far,same⟩
  have y : ReaderCount.DualSide F s r Y X ρ :=
    ⟨byy,bx,ind.2.2.2.1.symm,ng,right,left,q.lin,far,fun j a b => same j b a⟩
  obtain ⟨P,b,img,fix,cost⟩ := q.ready p
  obtain ⟨Q,c,up,first,v⟩ := x.buy rich q b img
  obtain ⟨R,d,raise,second,w⟩ := y.buy rich q c (fun _ h => up (img _ h))
  have save : 2 ≤ (F.filter (freeMap F ρ)).length := by
    obtain ⟨g,h,e,m,n⟩ := rz
    exact subLen (show [g,h].Nodup by simp [e])
      (show [g,h] ⊆ F.filter (freeMap F ρ) by
        simp [ReaderCount.member m z,ReaderCount.member n z])
  have repair : Repair R ρ 5 := fun S s u => fix S s (up.trans (raise.trans u))
  refine account p q.lin d (fun _ m => raise (up (img _ m))) (x.same y)
    (x.border y (first.trans raise) second) repair ?_
  unfold ReaderCount.richCap at v w
  split at v <;> split at w <;> split <;> omega

end
end MC.Cut.Strip.Fold.Triad
