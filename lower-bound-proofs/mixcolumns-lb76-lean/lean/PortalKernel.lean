import PortalNarrow
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Drop
variable {L : List Nat} {n : Nat}

/-- Retain the precise one-dimensional update forgotten by Batch.addOne. -/
theorem addOneExact (q : Batch F L ρ n) (p : Valid F) (ts : t ∈ positions) (nl : t ≠ 7)
    (fresh : t ∉ L) (lx : localTo t X) (mx : X ∈ stage F) (nz : X ≠ 0) :
    ∃ τ, Batch F (t::L) τ (5+n) ∧ τ X = 0 ∧ (∀ x, τ x = ρ x ∨ τ x = ρ x ^^^ X) ∧
      ∀ i ∈ positions, i ≠ t → ∀ x, localTo i x → τ x = ρ x := by
  obtain ⟨K,P,nd,sub,gate,region,b,cost,ready,fix⟩ := q.prep
  obtain ⟨f,dx,g,J,nd1,sub1,gate1,region1,extend⟩ := flexible p ts lx mx nz
  obtain ⟨Q,c,inc,keep,seen,fee⟩ := extend P b
  let σ := project t X f
  let τ := plus σ ρ
  have far (i) (d : i ∈ positions) (e : i ≠ t) (x) (l : localTo i x) : τ x = ρ x := by
    unfold τ plus σ;rw [off (other ts d e.symm l)];bv_decide
  have on (x) (l : localTo t x) : τ x = σ x := by
    unfold τ plus;rw [q.outside _ ts fresh _ l];bv_decide
  have away (x) (m : x ∈ K) : nib t x = 0 := by
    obtain ⟨_,i,u,v,l⟩ := region _ m
    exact other ts u (fun e => fresh (e.symm ▸ v)) l
  have keepOld (x) (h : nib t x = 0) : τ x = ρ x := by
    unfold τ plus σ;rw [off h];bv_decide
  refine ⟨τ,⟨(linearProj ts lx f).merge q.lin,?_,?_,?_,?_⟩,?_,(by intro x;unfold τ plus σ project;split <;> bv_decide),far⟩
  · intro i u v x l
    simp at v
    exact (far i u v.1 x l).trans (q.outside i u v.2 x l)
  · intro x m
    by_cases o : nib t x = 0
    · rw [keepOld _ o];exact q.pureImage _ m
    rw [on _ ((stageInfo p.fr).2.2.1 _ m _ ts o)]
    exact stagePure p ts lx f _ m
  · intro i u v x l
    rcases List.mem_cons.mp v with rfl|d
    · rw [on _ l]
      have full := (show ∀ j ∈ positions, nib j (stripe j) = 15 by native_decide) _ ts
      have law := (show ∀ f : Nib, globalCost false f = 5 → ∀ y : Nib, dot f y →
          dot f 15 ∧ dot f (15 ^^^ y) = false by native_decide) _ g _ dx
      unfold σ project;split
      · rename_i yes
        intro eq
        have w : x = stripe i ^^^ X := by bv_decide
        rw [w,nibXor,full,law.2] at yes;contradiction
      rename_i no
      intro eq;rw [eq,full,law.1] at no;contradiction
    have ne : i ≠ t := fun e => fresh (e ▸ d)
    rw [far _ u ne _ l]
    exact q.noFullOn _ u d _ l
  · have nd2 : (K ++ J).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨nd,nd1,?_⟩
      intro x m y h eq;subst y
      have z := MC.Cut.extract t ts x 0 ((away _ m).trans (nib0 _).symm)
      exact (region1 _ h).2 (by simpa [show x &&& stripe t = x from (region1 _ h).1] using z)
    refine ⟨K ++ J,Q,nd2,List.append_subset.mpr ⟨sub,sub1⟩,List.append_subset.mpr ⟨gate,gate1⟩,
      ?_,c,by rw [List.length_append];omega,?_,?_⟩
    · intro x m
      rcases List.mem_append.mp m with u|u
      · obtain ⟨w,i,a,d,e⟩ := region _ u
        exact ⟨w,i,a,List.mem_cons_of_mem _ d,e⟩
      exact ⟨(region1 _ u).2,t,ts,List.mem_cons_self,(region1 _ u).1⟩
    · intro x m
      rcases List.mem_append.mp m with h|h
      · rcases List.mem_append.mp h with z|z
        · rw [keepOld _ (away _ z)];exact inc (ready _ (List.mem_append_left _ z))
        rw [on _ (region1 _ z).1];exact seen _ (List.mem_append_left _ z)
      by_cases o : nib t x = 0
      · rw [keepOld _ o];exact inc (ready _ (List.mem_append_right _ h))
      rw [on _ ((stageInfo p.fr).2.2.1 _ ((stageInfo p.fr).1 h) _ ts o)]
      exact seen _ (List.mem_append_right _ h)
    intro R br incl pay
    have del : Delta Q σ := by
      intro x;unfold σ project;split
      · rw [show x ^^^ X ^^^ x = X by bv_decide];exact keep
      rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self
    have pr := price t ts nl (nib t X) f g
    rw [spreadEq ts lx] at pr
    change bill σ ≤ 5 at pr
    obtain ⟨S,cs,up,out,rate⟩ := restore br pay (σ:=σ) (τ:=ρ) (fun x => incl (del x))
      (fun x => by unfold τ plus;bv_decide)
    obtain ⟨U,ok,endcost⟩ := fix S cs (List.Subset.trans inc (List.Subset.trans incl up)) out
    exact ⟨U,ok,by omega⟩
  rw [on _ lx];simp [σ,project,dx]

theorem injectPairExact (s : w ∈ positions) (n : w ≠ 7) (a : localTo w Y) (d : localTo w Z)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (ne : Y ≠ Z)
    (b : Build [] P) (h : Y ∈ top P) (k : Z ∈ top P) (m : Y ^^^ Z ∈ top P) :
    ∃ σ Q, OnStripe w σ ∧ σ Y = 0 ∧ σ Z = 0 ∧ (∀ x, σ x = 0 → Portals.plane Y Z x) ∧ Build [] Q ∧ top P ⊆ top Q ∧
      (∀ x, localTo w x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + 8 := by
  have e := spreadEq s a;have g := spreadEq s d
  have c := table w s n _ _ (nonzero s a ny) (nonzero s d nz)
    (fun v => ne (e.symm.trans ((congrArg (spread w) v).trans g)))
  simp only [e,g] at c
  obtain ⟨f,u,y,z,G,_,r,i,t⟩ := c
  obtain ⟨Q,q,l,o,v⟩ := runList b (inputTop b) r
  refine ⟨drop2 w Y Z f u,Q,⟨(linearProj s a f).merge (linearProj s d u),?_⟩,
    y,z,(by intro x;unfold drop2 plus project Portals.plane; split <;> split <;> bv_decide),q,l,?_,?_,by omega⟩
  · intro x p;unfold drop2 plus;rw [off p,off p];bv_decide
  · intro x p;have j := i (nib w x);rw [spreadEq s p] at j;exact o j
  intro x;apply l
  have z0 : (0 : Mask) ∈ top P := List.mem_cons_self
  unfold drop2 plus project
  split <;> split
  · rw [show x ^^^ Y ^^^ (x ^^^ Z) ^^^ x ^^^ x = Y ^^^ Z by bv_decide];exact m
  · rw [show x ^^^ Y ^^^ x ^^^ x ^^^ x = Y by bv_decide];exact h
  · rw [show x ^^^ (x ^^^ Z) ^^^ x ^^^ x = Z by bv_decide];exact k
  rw [show x ^^^ x ^^^ x ^^^ x = 0 by bv_decide];exact z0

/-- The kernel of the simultaneous projection is no larger than the
span of the two selected ordinary masks, including coincident stripes. -/
theorem kernelPair (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (us : u ∈ positions) (un : u ≠ 7)
    (ly : localTo u Y) (y : Y ∈ stage F) (ny : Y ≠ 0) :
    ∃ ρ P n, Lin ρ ∧ ρ X = 0 ∧ ρ Y = 0 ∧ (∀ x, ρ x = 0 → Portals.plane X Y x) ∧
      Build [] P ∧ Images F P ρ ∧ Repair P ρ n ∧ Bundle.totalCost P + n ≤ kept F + 10 := by
  by_cases eq : X = Y
  · subst Y
    obtain ⟨ρ,b,x,k,_⟩ := addOneExact (batchNil p) p bx.pos tn (by simp) bx.lane bx.st bx.ne
    obtain ⟨P,h,im,d,c⟩ := b.ready p
    refine ⟨ρ,P,_,b.lin,x,x,?_,h,im,d,by omega⟩
    intro z hz;have q := k z;unfold id at q;unfold Portals.plane;bv_decide
  by_cases ne : t = u
  · subst u
    obtain ⟨P,b,i,c⟩ := start p
    obtain ⟨R,br,up,xy,f⟩ := b.extendBase (i bx.st) (i y)
      (laneOf bx.pos ((Ripple.oneSpace t).add bx.lane ly))
    obtain ⟨σ,Q,w,x,z,k,q,e,h,d,g⟩ := injectPairExact bx.pos tn bx.lane ly bx.ne ny eq br
      (up.base (i bx.st)) (up.base (i y)) xy
    refine ⟨σ,Q,_,w.toLin,x,z,k,q,?_,single d,by omega⟩
    intro v mv
    by_cases j : nib t v = 0
    · rw [w.outside _ j];exact e (up.base (i mv))
    exact h _ ((stageInfo p.fr).2.2.1 _ mv _ bx.pos j)
  obtain ⟨ρ,b,x,k,_⟩ := addOneExact (batchNil p) p bx.pos tn (by simp) bx.lane bx.st bx.ne
  obtain ⟨σ,c,z,h,o⟩ := addOneExact b p us un (by simp [Ne.symm ne]) ly y ny
  obtain ⟨P,v,i,d,cost⟩ := c.ready p
  refine ⟨σ,P,_,c.lin,(o _ bx.pos ne _ bx.lane).trans x,z,?_,v,i,d,by omega⟩
  intro j hj
  have a1 := k j;have a2 := h j;unfold id at a1;unfold Portals.plane;bv_decide
end
end MC.Cut.Strip.Fold.Triad.PortalFour
