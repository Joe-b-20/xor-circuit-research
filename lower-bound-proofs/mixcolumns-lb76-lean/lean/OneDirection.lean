import Octet

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd move Conflict)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}

private theorem projectKept (ok : Computes F) : ∃ G, Valid G ∧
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

private theorem projectMixed (ok : Computes F) (mx : x ∈ wires F)
    (x0 : nib 0 x ≠ 0) (x3 : nib 3 x ≠ 0) :
    ∃ V : Word, V.Nodup ∧ V ⊆ (base F).map key ∧ (∀ y ∈ V, act y) ∧ 35 ≤ V.length := by
  obtain ⟨G,v,t,b⟩ := projectKept ok
  obtain ⟨V,n,i,h,j,_⟩ := witnessLow v t
  have n0 : nib 0 (key x) ≠ 0 := by rwa [(TwoGap.Shear.keyNibs x).1]
  have n3 : nib 3 (key x) ≠ 0 := by rwa [(TwoGap.Shear.keyNibs x).2.1]
  have wk : key x ∈ wires G := b _ mx (fun ee => n0 (by rw [ee];rfl))
  have := (Core.submittedMixed v.ok ⟨_,wk,n0,n3⟩).2
  exact ⟨V,n,i,h,by omega⟩

private theorem existsMixed (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F) :
    ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 := by
  rcases overSparse ok with h|⟨_,_,_,m,_⟩
  · omega
  obtain ⟨_,j,_⟩ := List.mem_map.mp m
  obtain ⟨g,k,_⟩ := List.mem_map.mp j
  obtain ⟨mg,a⟩ := List.mem_filter.mp k
  simp only [Bool.and_eq_true,bne_iff_ne] at a
  exact ⟨_,allWires ok.1 mg (by simp [eqn] : val g ∈ eqn g),a.1.2,a.2⟩

open TwoGap.Shear (fixOut change change_val move_act)

private abbrev transformed (e : Mask) (F : List Gate) :=
    outputs.map (fixOut e) ++ (F.map (TwoGap.Shear.change e) ++ TwoGap.Shear.base)

private theorem shearPreimage (ok : Computes F) (he : Triple.high e = e)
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

private theorem shearSupport (ok : Computes F) (he : Triple.high e = e)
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

private theorem liftVia {V R : Word} {f : Mask → Mask} (h : V ⊆ R.map f) :
    ∃ L : Word, L ⊆ R ∧ L.map f = V := by
  induction V with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons v V ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp a
    obtain ⟨L,s,rfl⟩ := ih b
    exact ⟨x::L,List.cons_subset.mpr ⟨m,s⟩,rfl⟩

/-- For every high mask e, at least 35 active keys remain distinct
    after applying the parity shear with offset e. -/
theorem shear35 (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (he : Triple.high e = e) :
    ∃ L : Word, (L.map (move e)).Nodup ∧ L ⊆ (base F).map key ∧
      (∀ y ∈ L, act y) ∧ 35 ≤ L.length := by
  obtain ⟨x,t,n,m⟩ := existsMixed ok cap
  obtain ⟨w,h,_⟩ := TwoGap.Shear.restore he ok outputs (List.Subset.refl _)
  have p : Computes (transformed e F) := ⟨w,fun _ j => h j⟩
  have q : move e x ∈ wires (transformed e F) :=
    TwoGap.Shear.after _ _ ((TwoGap.Shear.run he ok.1).2 _ t)
  have r : nib 0 (move e x) ≠ 0 ∧ nib 3 (move e x) ≠ 0 := by
    unfold nib at n m
    unfold Triple.high stripe at he
    unfold nib move
    bv_decide
  obtain ⟨V,nd,sub,ac,len⟩ := projectMixed p q r.1 r.2
  obtain ⟨L,s,rfl⟩ := liftVia (R:=(base F).map key) (f:=move e)
    (show V ⊆ _ from fun _ j => shearSupport ok he (sub j) (ac _ j))
  exact ⟨L,nd,s,fun _ j => by simpa only [move_act he] using ac _ (List.mem_map_of_mem j),
    by simpa using len⟩

/-- At most 36 distinct active keys, including the eight active inputs. -/
theorem active36 (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    {V : Word} (n : V.Nodup) (s : V ⊆ (base F).map key) (a : ∀ x ∈ V, act x) :
    V.length ≤ 36 := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧
      ¬Triple.quiet w)) := by unfold S; native_decide
  have table (y : Mask) (m : y ∈ S.map key) :
      y ∈ (base F).map key ∧ ¬act y := by
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,h,q⟩ := of_decide_eq_true (List.all_eq_true.mp check _ j)
    have t : x ∈ wires F :=
      v.elim (fun u => List.mem_append_right _ u) (fun u => ok.2 _ u)
    rw [actKey]
    exact ⟨rootOfVisible ok t q,h⟩
  have d : (V ++ S.map key).Nodup := by
    refine List.nodup_append.mpr ⟨n,by unfold S; native_decide,?_⟩
    intro x m y t r
    exact (table y t).2 (r ▸ a _ m)
  have sub : V ++ S.map key ⊆ (base F).map key := by
    intro x m
    exact (List.mem_append.mp m).elim (fun u => s u) (fun u => (table _ u).1)
  have z := countExcess d sub
  rw [List.length_append,List.length_map,show S.length = 8 from rfl] at z
  change V.length + 8 + over F ≤
    ((F.filter charged).map val ++ inputs.filter (fun x => !Triple.quiet x)).length at z
  rw [List.length_append,List.length_map,
      show (inputs.filter (fun x => !Triple.quiet x)).length = 12 by native_decide] at z
  omega

private theorem distinctSources {L : Word} (nd : (L.map (move e)).Nodup) :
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

private theorem collides (a : Conflict F x y) :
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

private theorem equalOffset (a : Conflict F x y) : key x ^^^ key y = Triple.high (x ^^^ y) := by
  have l := a.zero
  have r := a.three
  unfold nib at l r
  unfold key Triple.high stripe
  bv_decide

private theorem selectMissing (ok : Computes F) {L : Word} (nd : (L.map (move e)).Nodup)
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

/-- A fixed odd high offset occurs on just one unordered pair of the
    projected active values. Both inputs and intermediate wires count. -/
theorem uniqueConflict (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (a : Conflict F x y) (b : Conflict F z w) (same : nib 7 x ^^^ nib 7 y = nib 7 z ^^^ nib 7 w) :
    (key x = key z ∧ key y = key w) ∨ (key x = key w ∧ key y = key z) := by
  let t := Triple.high (x ^^^ y)
  have ht : Triple.high t = t := by unfold t Triple.high;bv_decide
  have eq : Triple.high (z ^^^ w) = t := by
    unfold nib at same
    unfold t Triple.high stripe
    bv_decide
  obtain ⟨L,nd,s,m,h⟩ := shear35 ok cap ht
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
    have k := active36 ok cap n inc all
    simp only [List.length_cons] at k
    omega
  have r : key x ^^^ key y = key z ^^^ key w := by rw [equalOffset a,equalOffset b,eq]
  bv_decide


/-- At a forced high difference, shear and compact while retaining
    every nonzero projected value of the submitted program. -/
theorem compactAt (ok : Computes F)
    (bound : ∀ V : Word, V.Nodup → V ⊆ (base F).map key → (∀ y ∈ V, act y) → V.length ≤ 36)
    (a : Conflict F x y) (eq : Triple.high (x ^^^ y) = e) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length ≤ 27 ∧
    (∀ v ∈ wires F, act v → move e (key v) ∈ wires G) ∧
    (∀ g ∈ TwoGap.M G 0 3, ∃ v ∈ wires F, act v ∧ val g = move e (key v)) := by
  have he : Triple.high e = e := by rw [←eq];unfold Triple.high;bv_decide
  obtain ⟨w,h,_⟩ := TwoGap.Shear.restore he ok outputs (List.Subset.refl _)
  have p : Computes (transformed e F) := ⟨w,fun _ j => h j⟩
  obtain ⟨G,v,t,b⟩ := projectKept p
  obtain ⟨V,nd,sub,ac,len,_⟩ := witnessLow v t
  obtain ⟨L,s,rfl⟩ := liftVia (R:=(base F).map key) (f:=move e)
    (show V ⊆ _ from fun _ j => shearSupport ok he (sub j) (ac _ j))
  have live : (G.filter Triple.live).length ≤ 27 := by
    obtain ⟨u,iu,au,nu,_⟩ := selectMissing ok nd a eq
    have d : (u::L).Nodup := List.nodup_cons.mpr ⟨nu,(distinctSources nd).1⟩
    have c : u::L ⊆ (base F).map key := List.cons_subset.mpr ⟨iu,s⟩
    have all : ∀ z ∈ u::L, act z := by
      intro z m
      rcases List.mem_cons.mp m with rfl|m
      · exact au
      simpa only [move_act he] using ac _ (List.mem_map_of_mem m)
    have k := bound _ d c all
    rw [List.length_map] at len
    rw [List.length_cons] at k
    omega
  have commute (u : Mask) : move e (key u) = key (move e u) := by
    unfold move
    rw [oddKey]
    unfold key stripe
    unfold Triple.high stripe at he
    bv_decide
  refine ⟨G,v,live,?_,?_⟩
  · intro u j q
    have m : move e u ∈ wires (transformed e F) :=
      TwoGap.Shear.after _ _ ((TwoGap.Shear.run he ok.1).2 _ j)
    rw [commute]
    apply b _ m
    intro n
    have d : act (key (move e u)) := by rwa [actKey,move_act he]
    rw [n] at d
    exact (by native_decide : ¬act 0) d
  intro g j
  obtain ⟨k,f⟩ := List.mem_filter.mp j
  simp only [Bool.and_eq_true] at f
  have liveG := (Bool.and_eq_true_iff.mp f.1.1).1
  have u := (Bool.and_eq_true_iff.mp liveG).1
  have pay : charged g := by
    unfold charged Seventh.incoming
    unfold Triple.live Triple.feed at liveG
    have q : Triple.quiet (val g) = false := by simp [Triple.quiet,u]
    grind only
  obtain ⟨z,l,d⟩ := List.mem_map.mp (t.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,pay⟩)))
  have m : z ∈ wires (transformed e F) :=
    List.mem_append_left _ ((List.filter_sublist.map val).subset l)
  rw [←d,actKey] at u
  obtain ⟨r,jr,ar,rfl⟩ := shearPreimage ok he m u
  exact ⟨_,jr,ar,d.symm.trans (commute _).symm⟩

/-- At a forced high difference, shear and compact while retaining
    every nonzero projected value of the submitted program. -/
theorem compactShear (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (a : Conflict F x y) (eq : Triple.high (x ^^^ y) = e) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length ≤ 27 ∧
    (∀ v ∈ wires F, act v → move e (key v) ∈ wires G) ∧
    (∀ g ∈ TwoGap.M G 0 3, ∃ v ∈ wires F, act v ∧ val g = move e (key v)) :=
  compactAt ok (fun _ => active36 ok cap) a eq

end
end MC.Cut.Strip.Fold.Triad.Exterior
