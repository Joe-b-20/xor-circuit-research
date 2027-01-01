import Octet33

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd move Conflict)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}

namespace MixedProjection

theorem projectKept (ok : Computes F) : ∃ G, Valid G ∧
    ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key) ∧
    ∀ x ∈ wires F, key x ≠ 0 → key x ∈ wires G := by
  obtain ⟨a,b⟩ := run activeBits (by native_decide) ok.1
  obtain ⟨c,d⟩ := run (~~~activeBits) (by native_decide) ok.1
  let U := F.map (part activeBits) ++ F.map (part (~~~activeBits))
  have f (L : List Mask) (s : L ⊆ outputs) : containsAll (0 :: inputs) (L.map finish ++ U) := by
    induction L with
    | nil => change containsAll (0 :: inputs) U; unfold U; exact splice a c
    | cons x L ih =>
      obtain ⟨h,t⟩ := List.cons_subset.mp s
      have m := ok.2 _ h
      have p1 := b _ m
      have p2 := d _ m
      have incl (x : Mask) (v : x ∈ wires0 (F.map (part activeBits)) ∨
          x ∈ wires0 (F.map (part (~~~activeBits)))) : x ∈ wires0 (L.map finish ++ U) := by
        simp only [wires0,U,List.map_append,List.mem_append] at v ⊢
        grind only
      exact ⟨incl _ (.inl p1),incl _ (.inr p2),ih t⟩
  have o : outputs ⊆ wires0 (outputs.map finish ++ U) := by
    intro x h
    apply List.mem_append.mpr
    apply Or.inl
    exact List.mem_map.mpr ⟨finish x,List.mem_append.mpr (.inl (List.mem_map_of_mem h)),done_val x⟩
  obtain ⟨G,w,fr,_,s,k⟩ := Core.discardZero (f outputs (List.Subset.refl _))
  have v : Valid G := ⟨⟨w,fun y m => k _ (o m) (fun ee =>
      (show (0 : Mask) ∉ outputs by native_decide) (ee ▸ m))⟩,fr⟩
  have t := (s.filter charged).map val
  obtain ⟨q,r⟩ := clean F
  unfold U at t
  rw [List.filter_append,q,List.nil_append,List.filter_append,r,List.append_nil,
    filter_project _ (fun g => (fresh_part g).1),List.map_map] at t
  have same : val ∘ part activeBits = key ∘ val := by
    funext g
    exact part_val _ _
  rw [same,←List.map_map] at t
  refine ⟨G,v,t,?_⟩
  intro x mx nz
  apply k _ _ nz
  have bt : key x ∈ wires0 (F.map (part activeBits)) := b _ mx
  simp only [wires0,U,List.map_append,List.mem_append] at bt ⊢
  grind only

open TwoGap.Shear (fixOut change change_val move_act)

abbrev transformed (e : Mask) (F : List Gate) :=
    outputs.map (fixOut e) ++ (F.map (TwoGap.Shear.change e) ++ TwoGap.Shear.base)

theorem shearPreimage (ok : Computes F) (he : Triple.high e = e)
    (m : x ∈ wires (transformed e F)) (a : act x) :
    ∃ y ∈ wires F, act y ∧ move e y = x := by
  simp only [wires,transformed,List.map_append,List.mem_append] at m
  rcases m with (t|(t|t))|t
  · obtain ⟨g,j,rfl⟩ := List.mem_map.mp t
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp j
    have d : val (fixOut e v) = v := by unfold val fixOut move; bv_decide
    rw [d] at a ⊢
    have test : outputs.all (fun z => !odd z || !act z) := by native_decide
    have c := List.all_eq_true.mp test _ h
    exact ⟨_,ok.2 _ h,a,by simp [move,show odd v = false by simpa [a] using c]⟩
  · obtain ⟨g,j,rfl⟩ := List.mem_map.mp t
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp j
    rw [change_val,move_act he] at a
    exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem h),a,(change_val ..).symm⟩
  · have test : (TwoGap.Shear.base.map val).all (fun z => !act z) := by native_decide
    have c := List.all_eq_true.mp test _ t
    simp [a] at c
  · have test : inputs.all (fun z => !odd z || !act z) := by native_decide
    have c := List.all_eq_true.mp test _ t
    exact ⟨_,List.mem_append_right _ t,a,by simp [move,show odd x = false by simpa [a] using c]⟩

theorem shearSupport (ok : Computes F) (he : Triple.high e = e)
    (m : x ∈ (base (transformed e F)).map key) (a : act x) :
    x ∈ ((base F).map key).map (move e) := by
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp m
  rw [actKey] at a
  have sb : (base (transformed e F)).Sublist (wires (transformed e F)) :=
    List.Sublist.append (List.filter_sublist.map val) List.filter_sublist
  obtain ⟨y,k,b,rfl⟩ := shearPreimage ok he (sb.subset t) a
  refine List.mem_map.mpr ⟨_,rootOfVisible ok k (by simp [Triple.quiet,b]),?_⟩
  unfold move
  rw [oddKey]
  unfold key stripe
  unfold Triple.high stripe at he
  bv_decide

theorem liftVia {V R : Word} {f : Mask → Mask} (h : V ⊆ R.map f) :
    ∃ L : Word, L ⊆ R ∧ L.map f = V := by
  induction V with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons v V ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨L,s,rfl⟩ := ih b
    exact ⟨x::L,List.cons_subset.mpr ⟨m,s⟩,rfl⟩

/-- Two different mixed low pairs remain different under every high shear.
    Their presence forces at least 28 live gates in the compact projection. -/
theorem projectTwo (ok : Computes F)
    (mix : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ TwoGap.lowKey x ≠ TwoGap.lowKey y)
    (he : Triple.high e = e) :
    ∃ G, Valid G ∧ 28 ≤ (G.filter Triple.live).length ∧ 2 ≤ (TwoGap.M G 0 3).length ∧
      (∀ x ∈ wires F, act x → move e (key x) ∈ wires G) ∧
      ∃ L : Word, (L.map (move e)).Nodup ∧ L ⊆ (base F).map key ∧
        (∀ y ∈ L, act y) ∧ L.length = (G.filter Triple.live).length + 8 := by
  obtain ⟨w,h,_⟩ := TwoGap.Shear.restore he ok outputs (List.Subset.refl _)
  have p : Computes (transformed e F) := ⟨w,fun _ j => h j⟩
  obtain ⟨G,v,t,b⟩ := projectKept p
  have keep (x : Mask) (m : x ∈ wires F) (a : act x) : move e (key x) ∈ wires G := by
    have q : move e x ∈ wires (transformed e F) :=
      TwoGap.Shear.after _ _ ((TwoGap.Shear.run he ok.1).2 _ m)
    have r : move e (key x) = key (move e x) := by
      unfold move
      rw [oddKey]
      unfold key stripe
      unfold Triple.high stripe at he
      bv_decide
    rw [r]
    apply b _ q
    intro z
    have u : act (key (move e x)) := by rwa [actKey,move_act he]
    rw [z] at u
    exact (by native_decide : ¬act 0) u
  have lift (x : Mask) (m : x ∈ wires F) (l : nib 0 x ≠ 0) (r : nib 3 x ≠ 0) :
      ∃ g ∈ TwoGap.M G 0 3, TwoGap.lowKey (val g) = TwoGap.lowKey x := by
    have a : act x := by unfold act stripe;unfold nib at l;bv_decide
    have c : nib 0 (move e (key x)) = nib 0 x ∧ nib 3 (move e (key x)) = nib 3 x := by
      unfold Triple.high stripe at he
      unfold nib move key stripe
      bv_decide
    obtain ⟨g,j,_,k,d⟩ := TwoGap.fullMixed v (.inl ⟨rfl,rfl⟩) (keep _ m a)
      (by rwa [c.1]) (by rwa [c.2])
    exact ⟨_,j,Prod.ext (k.trans c.1) (d.trans c.2)⟩
  have two : 2 ≤ (TwoGap.M G 0 3).length := by
    apply Nat.le_of_not_gt;intro small
    obtain ⟨x,m,l,r,y,q,j,k,ne⟩ := mix
    obtain ⟨g,pg,cg⟩ := lift _ m l r
    obtain ⟨f,pf,cf⟩ := lift _ q j k
    have pos := List.length_pos_of_mem pg
    obtain ⟨z,u⟩ := List.length_eq_one_iff.mp (show (TwoGap.M G 0 3).length = 1 by omega)
    rw [u] at pg pf
    have eq : g = f := (List.mem_singleton.mp pg).trans (List.mem_singleton.mp pf).symm
    exact ne (by rw [←cg,←cf,eq])
  have lo : 28 ≤ (G.filter Triple.live).length := by
    apply Nat.le_of_not_gt;intro low
    have small := TwoGap.oneMixedOnly v (by omega)
    omega
  obtain ⟨V,nd,sub,ac,len,_⟩ := witnessLow v t
  obtain ⟨L,s,rfl⟩ := liftVia (R:=(base F).map key) (f:=move e)
    (show V ⊆ _ from fun _ j => shearSupport ok he (sub j) (ac _ j))
  exact ⟨G,v,lo,two,keep,L,nd,s,fun _ j => by simpa only [move_act he] using ac _ (List.mem_map_of_mem j),
    by simpa using len⟩

theorem shear36 (ok : Computes F)
    (mix : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ TwoGap.lowKey x ≠ TwoGap.lowKey y)
    (he : Triple.high e = e) :
    ∃ L : Word, (L.map (move e)).Nodup ∧ L ⊆ (base F).map key ∧
      (∀ y ∈ L, act y) ∧ 36 ≤ L.length := by
  obtain ⟨_,_,lo,_,_,L,nd,s,a,h⟩ := projectTwo ok mix he
  exact ⟨L,nd,s,a,by omega⟩

theorem distinctSources {L : Word} (nd : (L.map (move e)).Nodup) :
    L.Nodup ∧ (∀ a ∈ L, ∀ b ∈ L, move e a = move e b → a = b) := by
  induction L with
  | nil => simp
  | cons z L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    obtain ⟨d,h⟩ := ih nd.2
    refine ⟨List.nodup_cons.mpr ⟨fun m => nd.1 (List.mem_map_of_mem m),d⟩,?_⟩
    intro a m b n r
    rcases List.mem_cons.mp m with rfl|ma <;> rcases List.mem_cons.mp n with rfl|mb
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨b,mb,r.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨a,ma,r⟩)).elim
    · exact h _ ma _ mb r

theorem collides (a : Conflict F x y) :
    key x ≠ key y ∧ move (Triple.high (x ^^^ y)) (key x) =
      move (Triple.high (x ^^^ y)) (key y) := by
  obtain ⟨_,_,_,_,u,v,o⟩ := a
  unfold move
  rw [oddKey,oddKey]
  unfold odd TwoGap.Shear.parity
  unfold TwoGap.Shear.parity at o
  unfold key Triple.high stripe
  unfold nib at u v o ⊢
  bv_decide

theorem equalOffset (a : Conflict F x y) : key x ^^^ key y = Triple.high (x ^^^ y) := by
  have l := a.zero
  have r := a.three
  unfold nib at l r
  unfold key Triple.high stripe
  bv_decide

theorem selectMissing (ok : Computes F) {L : Word} (nd : (L.map (move e)).Nodup)
    (a : Conflict F x y) (eq : Triple.high (x ^^^ y) = e) :
    ∃ u ∈ (base F).map key, act u ∧ u ∉ L ∧ (u = key x ∨ u = key y) := by
  obtain ⟨dif,hit⟩ := collides a
  rw [eq] at hit
  have ax := a.ax
  have ay := a.ay
  by_cases h : key x ∈ L
  · exact ⟨_,rootOfVisible ok a.right (by simp [Triple.quiet,ay]),by rwa [actKey],
      fun m => dif ((distinctSources nd).2 _ h _ m hit),.inr rfl⟩
  exact ⟨_,rootOfVisible ok a.left (by simp [Triple.quiet,ax]),by rwa [actKey],h,.inl rfl⟩

end MixedProjection
open MixedProjection

/-- A fixed odd high offset occurs on just one unordered pair of the
    projected active values. Both inputs and intermediate wires count. -/
theorem uniqueConflict33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (mix : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ TwoGap.lowKey x ≠ TwoGap.lowKey y)
    (a : Conflict F x y) (b : Conflict F z w) (same : nib 7 x ^^^ nib 7 y = nib 7 z ^^^ nib 7 w) :
    (key x = key z ∧ key y = key w) ∨ (key x = key w ∧ key y = key z) := by
  let t := Triple.high (x ^^^ y)
  have ht : Triple.high t = t := by unfold t Triple.high;bv_decide
  have eq : Triple.high (z ^^^ w) = t := by
    unfold nib at same
    unfold t Triple.high stripe
    bv_decide
  obtain ⟨L,nd,s,m,h⟩ := shear36 ok mix ht
  obtain ⟨u,iu,au,nu,p⟩ := selectMissing ok nd a rfl
  obtain ⟨v,iv,av,nv,q⟩ := selectMissing ok nd b eq
  have c : u = v := by
    apply Classical.byContradiction;intro uv
    have n : (u::v::L).Nodup := List.nodup_cons.mpr
      ⟨by simp [uv,nu],List.nodup_cons.mpr ⟨nv,(distinctSources nd).1⟩⟩
    have inc : u::v::L ⊆ (base F).map key :=
      List.cons_subset.mpr ⟨iu,List.cons_subset.mpr ⟨iv,s⟩⟩
    have all : ∀ x ∈ u::v::L, act x := by
      intro j l
      rcases List.mem_cons.mp l with rfl|l
      · exact au
      rcases List.mem_cons.mp l with rfl|l
      · exact av
      exact m _ l
    have k := active37 ok cap n inc all
    simp only [List.length_cons] at k
    omega
  have r : key x ^^^ key y = key z ^^^ key w := by rw [equalOffset a,equalOffset b,eq]
  bv_decide

/-- At charge 33 with two different mixed low pairs, every odd shear
    attains exactly 28 live gates. The original active set has 37 keys,
    of which 36 stay distinct under the shear. -/
theorem saturated33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (mix : ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ TwoGap.lowKey x ≠ TwoGap.lowKey y)
    (he : Triple.high e = e) (o : odd e) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length = 28 ∧ 2 ≤ (TwoGap.M G 0 3).length ∧
      (∀ x ∈ wires F, act x → move e (key x) ∈ wires G) ∧
      ∃ (u : Mask) (L : Word), L.length = 36 ∧ (L.map (move e)).Nodup ∧
        (u::L).Nodup ∧ u::L ⊆ (base F).map key ∧ (∀ y ∈ u::L, act y) ∧
        (∀ x ∈ wires F, act x → key x ∈ u::L) := by
  obtain ⟨x,y,c,d⟩ := oddConflicts33 ok cap o
  have q : Triple.high (x ^^^ y) = e := by
    unfold nib at d
    unfold Triple.high stripe at he ⊢
    bv_decide
  obtain ⟨G,p,lo,two,keep,L,n,s,a,r⟩ := projectTwo ok mix he
  obtain ⟨u,i,b,m,_⟩ := selectMissing ok n c q
  have nd : (u::L).Nodup := List.nodup_cons.mpr ⟨m,(distinctSources n).1⟩
  have inc : u::L ⊆ (base F).map key := List.cons_subset.mpr ⟨i,s⟩
  have all : ∀ y ∈ u::L, act y := by
    intro y j
    rcases List.mem_cons.mp j with rfl|j
    · exact b
    exact a _ j
  have bound := active37 ok cap nd inc all
  rw [List.length_cons] at bound
  refine ⟨G,p,by omega,two,keep,u,L,by omega,n,nd,inc,all,?_⟩
  intro z w t
  apply Classical.byContradiction;intro no
  have k : key z ∈ (base F).map key := rootOfVisible ok w (by simp [Triple.quiet,t])
  have extra := active37 ok cap (List.nodup_cons.mpr ⟨no,nd⟩)
    (List.cons_subset.mpr ⟨k,inc⟩) (by
      intro y j
      rcases List.mem_cons.mp j with rfl|j
      · rwa [actKey]
      exact all _ j)
  rw [List.length_cons,List.length_cons] at extra
  omega

end
end MC.Cut.Strip.Fold.Triad.Exterior
