import FoldResult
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
/-- Local hypotheses, independent of the number of other affected blocks. -/
structure District (F : List Gate) (r t : Nat) : Prop where
  ok : Valid F
  pos : t ∈ positions
  lane : Ripple.InStripe F r t
  outside : ∀ i ∈ positions, block i = r → ¬Portals.view i t

theorem District.invisible (q : District F r t) (s : i ∈ positions) (k : block i = r) :
    Lens.window i &&& stripe t = 0 :=
  (show ∀ i ∈ positions, ∀ t ∈ positions,
    ¬Portals.view i t → Lens.window i &&& stripe t = 0 by native_decide)
    _ s _ q.pos (q.outside _ s k)

theorem District.mask (q : District F r t) (s : i ∈ positions) (k : block i = r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) : seeAt i x = erase t x := by
  have a := Portals.span q.ok (Ripple.oneSpace t) q.lane i s k _ m u n
  have v := q.invisible s k
  unfold localTo Flow.rest seeAt at a;unfold seeAt erase;bv_decide

theorem District.back (q : District F r t) (m : g ∈ F) (a : bothSides F r (val g))
    (n : x ∉ stage F) (l : x = g.1 ∨ x = g.2) : bothSides F r x := by
  obtain ⟨_,⟨i,s,b,u⟩,j,v,c,w⟩ := a
  obtain ⟨a,d⟩ := q.ok.closed _ m i s u
  obtain ⟨e,h⟩ := q.ok.closed _ m j v w
  exact ⟨n,⟨_,s,b,by rcases l with rfl|rfl <;> assumption⟩,_,v,c,
    by rcases l with rfl|rfl <;> assumption⟩

theorem District.locate (_q : District F r t) (_m : g ∈ F) (e : bothSides F r (val g)) :
    ∃ i ∈ usesAt F g, block i = r := by
  obtain ⟨i,s,h,u⟩ := e.2.1
  exact ⟨_,charged s u e.1,(blockPlace _ _ _).trans h⟩

theorem District.only (q : District F r t) (m : g ∈ F) (u : i ∈ usesAt F g)
    (y : block i = r) (v : j ∈ usesAt F g) (z : block j = r) : i = j := by
  have step (i j) (u : i ∈ usesAt F g) (v : j ∈ usesAt F g) (z : block j = r)
      (d : dropHigh j) (e : i = j-1) : False := by
    subst i
    have k := Ripple.allLow q.ok q.pos q.lane d z (q.outside _ (List.mem_filter.mp v).1 z)
      (tailVal (List.mem_map_of_mem m)) (used u)
    have := (List.mem_filter.mp v).2
    simp [privateAt,k] at this
  apply Classical.byContradiction;intro e
  rcases sameBlock (List.mem_filter.mp u).1 (List.mem_filter.mp v).1 e (y.trans z.symm) with ⟨d,l⟩|⟨d,l⟩
  · exact step i j u v z d l
  exact step j i v u y d l

theorem District.unique (q : District F r t) (b : ¬Forked F r)
    (m : h ∈ F) (w : splitAtMask F r t (val h))
    (u : g ∈ F) (e : i ∈ usesAt F g) (a : block i = r) (l : Child h g)
    (v : k ∈ F) (z : j ∈ usesAt F k) (c : block j = r) (d : Child h k) : g = k := by
  have p := q.ok
  have aux (g) (i) (u : g ∈ F) (e : i ∈ usesAt F g) (a : block i = r) (l : Child h g) :
      place F (val h) i ∈ usesAt F h ∧ block (place F (val h) i) = r := by
    have s := (List.mem_filter.mp e).1
    obtain ⟨o,y⟩ := p.closed _ u _ s (used e)
    exact ⟨charged s (by rcases l with h1|h1 <;> rw [h1] <;> assumption) w.1.1,
      (blockPlace _ _ _).trans a⟩
  obtain ⟨o,y⟩ := aux g i u e a l
  obtain ⟨s,z1⟩ := aux k j v z c d
  have eq := q.only m s z1 o y
  have n : val h &&& stripe t ≠ 0 := by
    intro e;apply w.2;unfold erase;bv_decide
  obtain ⟨k1,w1⟩ := bitOf n
  rw [BitVec.getLsbD_and,Bool.and_eq_true] at w1
  have invis (i) (s : i ∈ positions) (z : block i = r) : awayAt i k1 := by
    have e := congrArg (fun x : Mask => x.getLsbD k1) (q.invisible s z)
    simpa [awayAt,w1.2] using e
  apply Classical.byContradiction;intro ne
  exact b ⟨k1,(_,h),y,⟨m,o,invis _ (List.mem_filter.mp o).1 y,w1.1⟩,
    (i,g),(j,k),⟨u,e,invis _ (List.mem_filter.mp e).1 a,l,rfl⟩,
    ⟨v,z,invis _ (List.mem_filter.mp z).1 c,d,eq⟩,fun x => ne (congrArg Prod.snd x)⟩

theorem District.last (q : District F r t) (b : ¬Forked F r)
    (m : h ∈ F) (w : splitAtMask F r t (val h))
    (u : g ∈ F) (e : i ∈ usesAt F g) (a : block i = r) (l : Child h g)
    (n : ¬splitAtMask F r t (val g)) : erase t (val h) ∈ targets F r t := by
  apply List.mem_map_of_mem
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ⟨w,?_⟩⟩
  rintro ⟨k,y,d,v⟩
  obtain ⟨j,z,c⟩ := q.locate y d.1
  exact n ((q.unique b m w u e a l y z c v).symm ▸ d)

theorem District.start (q : District F r t) (m : g ∈ F) (c : splitAtMask F r t (val g))
    (n : g ∉ (arrivals F r).map Prod.snd) :
    ∃ h ∈ F, splitAtMask F r t (val h) ∧ Child h g := by
  obtain ⟨i,u,b⟩ := q.locate m c.1
  have p := q.ok;have s := (List.mem_filter.mp u).1
  have w := q.mask s b (tailVal (List.mem_map_of_mem m)) (nonstage u) (used u)
  apply Classical.byContradiction;intro o
  have step (x) (a : x ∈ wires F) (e : x = g.1 ∨ x = g.2) :
      rawIn F i x = Flow.rest i x := by
    by_cases z : x ∈ stage F
    · exact if_pos z
    have v := q.back m c.1 z e
    obtain ⟨h,y,rfl⟩ := List.mem_map.mp ((List.mem_append.mp a).resolve_right
      fun m => z ((stageInfo p.fr).1 m))
    have k : erase t (val h) = val h := Classical.byContradiction fun d => o ⟨_,y,⟨v,d⟩,e⟩
    obtain ⟨i1,i2⟩ := p.closed _ m _ s (used u)
    have u1 : usedAt F i (val h) := by rcases e with e|e <;> rw [e] <;> assumption
    simp [rawIn,z,Flow.rest,q.mask s b a z u1,k]
  apply n;apply List.mem_map.mpr;refine ⟨(i,g),arrival.mpr ⟨m,u,b,?_⟩,rfl⟩
  obtain ⟨l,y⟩ := parents p m
  unfold Flow.incoming
  rw [step _ l (.inl rfl),step _ y (.inr rfl)]
  intro h;apply c.2;rw [←w,←Lens.linear];unfold val pairAt;unfold Flow.rest at h;bv_decide

theorem District.count (q : District F r t) (b : ¬Forked F r) :
    (targets F r t).length ≤ (arrivals F r).length := by
  let S := F.filter fun g => decide (splitAtMask F r t (val g))
  let A := (arrivals F r).map Prod.snd
  let M := S.filter fun g => decide (g ∉ A)
  let L := S.filter fun g => decide (g ∈ A)
  have nd : S.Nodup := (gatesND q.ok.fr).filter _
  have desc (g) (m : g ∈ S) : g ∈ F ∧ splitAtMask F r t (val g) :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have ex (g) : ∃ h, g ∈ M → h ∈ S ∧ Child h g := by
    by_cases m : g ∈ M
    · obtain ⟨v,e⟩ := List.mem_filter.mp m
      obtain ⟨y,z⟩ := desc _ v
      obtain ⟨h,a,k,l⟩ := q.start y z (of_decide_eq_true e)
      exact ⟨_,fun _ => ⟨List.mem_filter.mpr ⟨a,decide_eq_true k⟩,l⟩⟩
    exact ⟨g,fun u => (m u).elim⟩
  let f := fun g => Classical.choose (ex g)
  have spec (g) (u : g ∈ M) : f g ∈ S ∧ Child (f g) g :=
    Classical.choose_spec (ex g) u
  have free : (M.map f ++ tails F r t).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND (nd.filter _) ?_,(gatesND q.ok.fr).filter _,?_⟩
    · intro g m k n e
      obtain ⟨a,c⟩ := desc _ (spec g m).1
      obtain ⟨u,v⟩ := desc _ (List.mem_filter.mp m).1
      obtain ⟨w,z⟩ := desc _ (List.mem_filter.mp n).1
      obtain ⟨i,s,d⟩ := q.locate u v.1
      obtain ⟨j,l,y⟩ := q.locate w z.1
      exact q.unique b a c u s d (spec g m).2 w l y (e.symm ▸ (spec k n).2)
    intro h m k n a
    subst k
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,z⟩ := desc _ (List.mem_filter.mp u).1
    exact (of_decide_eq_true (List.mem_filter.mp n).2).2 ⟨g,v,z,(spec g u).2⟩
  have l : M.map f ++ tails F r t ⊆ S := by
    intro h n
    rcases List.mem_append.mp n with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      exact (spec g u).1
    obtain ⟨a,k⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨a,decide_eq_true (of_decide_eq_true k).1⟩
  have a := subLen free l
  rw [List.length_append,List.length_map] at a
  have z := subLen (show L.Nodup from nd.filter _) (show L ⊆ A from
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have length : M.length + L.length = S.length := by
    unfold M L;generalize S = G
    induction G with
    | nil => rfl
    | cons g G ih => by_cases k : g ∈ A <;> simp [k] at ih ⊢ <;> omega
  unfold A at z;rw [List.length_map] at z
  rw [targets,List.length_map];omega



end
end MC.Cut.Strip.Fold
