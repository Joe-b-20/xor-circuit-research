import FoldNetwork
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

theorem Net.locate (_q : Net F r t W) (_m : g ∈ F) (e : bothSides F r (val g)) :
    ∃ i ∈ usesAt F g, block i = r := by
  obtain ⟨i,s,h,u⟩ := e.2.1
  exact ⟨_,charged s u e.1,(blockPlace _ _ _).trans h⟩

theorem Net.only (q : Net F r t W) (m : g ∈ F) (u : i ∈ usesAt F g)
    (y : block i = r) (v : j ∈ usesAt F g) (z : block j = r) : i = j := by
  have a := (q.dark (List.mem_filter.mp u).1).mpr y
  have b := (q.dark (List.mem_filter.mp v).1).mpr z
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact (q.prof.opposed m u v l (a.trans b.symm)).elim
  · exact l
  exact (q.prof.opposed m v u l (b.trans a.symm)).elim

theorem Net.unique (q : Net F r t W) (b : ¬Forked F r)
    (m : h ∈ F) (w : splitAtMask F r t (val h))
    (u : g ∈ F) (e : i ∈ usesAt F g) (a : block i = r) (l : Child h g)
    (v : k ∈ F) (z : j ∈ usesAt F k) (c : block j = r) (d : Child h k) : g = k := by
  have p := q.prof.ok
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

theorem Net.last (q : Net F r t W) (b : ¬Forked F r)
    (m : h ∈ F) (w : splitAtMask F r t (val h))
    (u : g ∈ F) (e : i ∈ usesAt F g) (a : block i = r) (l : Child h g)
    (n : ¬splitAtMask F r t (val g)) : erase t (val h) ∈ targets F r t := by
  apply List.mem_map_of_mem
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ⟨w,?_⟩⟩
  rintro ⟨k,y,d,v⟩
  obtain ⟨j,z,c⟩ := q.locate y d.1
  exact n ((q.unique b m w u e a l y z c v).symm ▸ d)

theorem Net.start (q : Net F r t W) (m : g ∈ F) (c : splitAtMask F r t (val g))
    (n : g ∉ (arrivals F r).map Prod.snd) :
    ∃ h ∈ F, splitAtMask F r t (val h) ∧ Child h g := by
  obtain ⟨i,u,b⟩ := q.locate m c.1
  have p := q.prof.ok;have s := (List.mem_filter.mp u).1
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

end
end MC.Cut.Strip.Fold
