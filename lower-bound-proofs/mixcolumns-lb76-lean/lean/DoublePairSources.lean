import Complete94
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}

/-- A double-entry gate is available at cost one at all positions that
see it fully. Each such position lies in the same block. -/
structure Source (F : List Gate) (X : Mask) (u v : Nat) : Prop where
  out : X ∉ stage F
  nz : X ≠ 0
  up : u ∈ positions
  vp : v ∈ positions
  ne : u ≠ v
  given : ∃ x ∈ stage F, ∃ y ∈ stage F, X = x ^^^ y
  loc : ∀ i ∈ positions, seeAt i X = X ↔ Portals.view i u ∧ Portals.view i v

  dark : ∀ i ∈ positions, seeAt i X = 0 → ¬Portals.view i u ∧ ¬Portals.view i v

theorem source (p : Valid F) (h : Double F r a) :
    ∃ u v, Source F (val a.2) u v := by
  have m : a ∈ arrivals F r := by simp [h.1]
  have n := nonstage (arrival.mp m).2.1
  have nz : val a.2 ≠ 0 := h.2.2.1 ▸ (arrival.mp m).2.2.2
  have l := h.2.2.2.1;have y := h.2.2.2.2.1
  have nx : a.2.1 ≠ 0 := fun eq => n (by simpa [val,eq] using y)
  have ny : a.2.2 ≠ 0 := fun eq => n (by simpa [val,eq] using l)
  obtain ⟨u,up,b1⟩ := laneStage p l nx
  obtain ⟨v,vp,b2⟩ := laneStage p y ny
  have d : u ≠ v := by
    intro e;subst v
    exact n (keepAll (arrival.mp m).1 l y (laneOf up ((Ripple.oneSpace u).add b1 b2)) p.ok.1 p.fr)
  refine ⟨u,v,n,nz,up,vp,d,⟨_,l,_,y,rfl⟩,?_,?_⟩
  case refine_2 =>
    intro i ip e
    have ds := stripeApart up vp d
    have z1 := viewLaw ip up b1;have z2 := viewLaw ip vp b2
    unfold val seeAt at e
    unfold localTo at b1 b2
    constructor
    · intro a;rw [if_pos a] at z1;unfold seeAt at z1;bv_decide
    intro a;rw [if_pos a] at z2;unfold seeAt at z2;bv_decide
  intro i ip
  refine ⟨seePair ip up vp b1 b2 nx ny d,?_⟩
  rintro ⟨e,f⟩
  have z1 := viewLaw ip up b1;have z2 := viewLaw ip vp b2
  rw [if_pos e] at z1;rw [if_pos f] at z2
  unfold seeAt at z1 z2 ⊢;unfold val;bv_decide

def Supplied (P : Bundle.Plan) (X : Mask) :=
  ∀ i ∈ positions, seeAt i X = X → X ∈ Bundle.stock P i

theorem Supplied.up (k : Supplied P X) (e : Extends P Q) : Supplied Q X :=
  fun i s h => e.store i (k i s h)

theorem Source.unique (q : Source F X u v) (a : i ∈ positions) (b : j ∈ positions)
    (x1 : seeAt i X = X) (x2 : seeAt j X = X) : block i = block j := by
  obtain ⟨m,n⟩ := (q.loc _ a).mp x1
  obtain ⟨w,z⟩ := (q.loc _ b).mp x2
  exact (show ∀ i ∈ positions, ∀ j ∈ positions, ∀ u ∈ positions, ∀ v ∈ positions,
    u ≠ v → Portals.view i u → Portals.view i v → Portals.view j u → Portals.view j v → block i = block j
    by native_decide) _ a _ b _ q.up _ q.vp q.ne m n w z

theorem Source.provide (q : Source F X u v) (d : Build F P) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Supplied Q X ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 1 := by
  by_cases haveX : ¬ ∃ i ∈ positions, seeAt i X = X
  · exact ⟨_,d,stays _,fun _ s m => (haveX ⟨_,s,m⟩).elim,by omega⟩
  have haveX := Classical.byContradiction haveX
  have first : ∃ i ∈ positions, seeAt i X = X ∧
      ∀ j ∈ positions, seeAt j X = X → i = j ∨ dropHigh j ∧ i = j-1 := by
    obtain ⟨i,s,u⟩ := haveX
    by_cases a : dropHigh i ∧ seeAt (i-1) X = X
    · obtain ⟨n,v⟩ := prevPlain a.1
      refine ⟨i-1,v,a.2,?_⟩
      intro j t w
      by_cases e : i-1 = j
      · exact .inl e
      exact .inr ((sameBlock v t e (q.unique v t a.2 w)).resolve_right fun h => n h.1)
    refine ⟨i,s,u,?_⟩
    intro j t w
    by_cases e : i = j
    · exact .inl e
    exact .inr ((sameBlock s t e (q.unique s t u w)).resolve_right fun h => a ⟨h.1,h.2 ▸ w⟩)
  obtain ⟨i,s,u,z⟩ := first
  obtain ⟨x,l,y,r,e⟩ := q.given
  obtain ⟨Q,c,up,m,n⟩ := d.extendAt s (here P _ (List.mem_cons_of_mem _ (d.cover l)))
    (here P _ (List.mem_cons_of_mem _ (d.cover r)))
  rw [←e] at m
  refine ⟨Q,c,up,?_,n⟩
  intro j b w
  rcases z j b w with rfl|⟨o,rfl⟩
  · exact m
  have g : j = 1 ∨ j = 4 := by simpa [dropHigh] using o
  have y : Lens.window (j-1) &&& stripe j = 0 := by rcases g with rfl|rfl <;> decide
  exact List.mem_append_right _ (borrowStock Q o m (by unfold seeAt at u;bv_decide))

def base (F : List Gate) (X Y x : Mask) := x ∈ stage F ∨ x = X ∨ x = Y

structure Data (F : List Gate) (X Y : Mask) : Prop where
  ok : Valid F
  sx : ∃ u v, Source F X u v
  sy : ∃ u v, Source F Y u v
  ne : X ≠ Y
  only : ∀ g ∈ F, ¬base F X Y (val g) → ∀ x, x = g.1 ∨ x = g.2 → x ∈ stage F → Fits F (val g) x
  line : ∀ i ∈ positions, ∃ T, (T = X ∨ T = Y) ∧ ∀ x ∈ wires F, x ∉ stage F → usedAt F i x →
    Flow.rest i x = 0 ∨ Flow.rest i x = T
  split : ∀ i ∈ positions, ∀ x, (x = X ∨ x = Y) → usedAt F i x → seeAt i x = 0 ∨ seeAt i x = x
  parents : ∀ g ∈ F, base F X Y (val g) → g.1 ∈ stage F ∧ g.2 ∈ stage F
  origin : ∀ x, x = X ∨ x = Y → ∃ g ∈ F, val g = x ∧ ∃ i ∈ positions, usedAt F i x ∧ seeAt i x ≠ x

theorem prepare (p : Valid F) (ind : Independent3 F)
    (cov : ∀ j, ∀ c ∈ arrivals F j, j = r ∨ j = s)
    (l : Double F r a) (h : Double F s b) : Data F (val a.2) (val b.2) := by
  have ma := arrival.mp (show a ∈ arrivals F r by simp [l.1])
  have mb := arrival.mp (show b ∈ arrivals F s by simp [h.1])
  have cases' (j) (c) (m : c ∈ arrivals F j) : c = a ∨ c = b := by
    rcases cov _ _ m with rfl|rfl
    · exact .inl (by simpa [l.1] using m)
    exact .inr (by simpa [h.1] using m)
  have dx := source p l
  have dy := source p h
  refine ⟨p,dx,dy,?_,?_,?_,?_,?_,?_⟩
  · intro e
    have d := sameGate p.fr mb.1 ma.1 e
    apply RankEdit.Pair.escapePlane ind b.2.1 b.2.2
    rintro x ⟨n,j,c,m,o⟩
    have u := (List.mem_filter.mp (arrival.mp m).2.1).1
    have z : c.2 = b.2 := by rcases cases' _ _ m with rfl|rfl <;> first | assumption | rfl
    rw [z] at o
    have raw (y) (e : rawIn F c.1 y = x) : x = y :=
      e.symm.trans ((rawCases p u _).resolve_left (fun t => n (e.symm.trans t))).2
    rcases o with w|w
    · exact .inr (.inl (raw _ w))
    exact .inr (.inr (.inl (raw _ w)))
  · intro g mg n x side st
    apply Classical.byContradiction;intro e
    obtain ⟨i,m,_⟩ := originArm p mg (fun o => n (.inl o)) side ⟨st,e⟩
    rcases cases' _ _ m with d|d
    · exact n (.inr (.inl (congrArg (fun c : Spot => val c.2) d)))
    exact n (.inr (.inr (congrArg (fun c : Spot => val c.2) d)))
  · intro i ip
    let T := if block i = r then val a.2 else val b.2
    have k (c) (m : c ∈ arrivals F (block i)) : Portals.signal F c = T := by
      unfold T;split
      next e => rw [e,l.1] at m;rw [List.mem_singleton.mp m,l.2.2.1]
      next e => rw [(cov _ _ m).resolve_left e,h.1] at m;rw [List.mem_singleton.mp m,h.2.2.1]
    have sp : Space (fun x => x = 0 ∨ x = T) := ⟨.inl rfl,by intro x y d f;bv_decide⟩
    exact ⟨T,by unfold T;split <;> simp,fun _ m n u =>
      Portals.span p sp (fun c v => .inr (k c v)) _ ip rfl _ m u n⟩
  · intro i t x orx u
    have z (g : Gate) (m : g ∈ F) (o : val g ∉ stage F)
        (k : g.1 ∈ stage F) (w : g.2 ∈ stage F) (v : usedAt F i (val g)) :
        seeAt i (val g) = 0 ∨ seeAt i (val g) = val g := by
      by_cases eq : seeAt i (val g) = val g
      · exact .inr eq
      let j := place F (val g) i
      have y : seeAt j (val g) = seeAt i (val g) := placedView _ o _
      have n : Flow.rest j (val g) ≠ 0 := by unfold Flow.rest;bv_decide
      have z : (j,g) ∈ arrivals F (block j) := arrival.mpr
        ⟨m,charged t v o,rfl,by simpa only [Flow.incoming,rawIn,k,w,if_true,val,restXor] using n⟩
      have t' (d : Spot) (l : (j,g) = d) (h : seeAt d.1 (val d.2) = 0) :
          seeAt i (val g) = 0 := y.symm.trans (by rw [←l] at h;exact h)
      rcases cases' _ _ z with c|c
      · exact .inl (t' _ c l.2.2.2.2.2.1)
      exact .inl (t' _ c h.2.2.2.2.2.1)
    rcases orx with rfl|rfl
    · exact z _ ma.1 (nonstage ma.2.1) l.2.2.2.1 l.2.2.2.2.1 u
    exact z _ mb.1 (nonstage mb.2.1) h.2.2.2.1 h.2.2.2.2.1 u
  · rintro g m (st|e|e)
    · exact (stageInfo p.fr).2.2.2.1 _ m st
    · rw [sameGate p.fr ma.1 m e];exact ⟨l.2.2.2.1,l.2.2.2.2.1⟩
    rw [sameGate p.fr mb.1 m e];exact ⟨h.2.2.2.1,h.2.2.2.2.1⟩
  · rintro x (rfl|rfl)
    · exact ⟨_,ma.1,rfl,_,(List.mem_filter.mp ma.2.1).1,Trail.used ma.2.1,
        fun e => ma.2.2.2 (l.2.2.1.trans (e.symm.trans l.2.2.2.2.2.1))⟩
    exact ⟨_,mb.1,rfl,_,(List.mem_filter.mp mb.2.1).1,Trail.used mb.2.1,
      fun e => mb.2.2.2 (h.2.2.1.trans (e.symm.trans h.2.2.2.2.2.1))⟩
end
end MC.Cut.Strip.Fold.Triad.Both
