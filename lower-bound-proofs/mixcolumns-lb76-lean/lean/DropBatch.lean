import Charge94
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

variable {L : List Nat} {n : Nat}

/-- A batch of stripe projections pays for its own replacement stage gates.
    K lists the original gates removed to pay for the new inputs. -/
structure Batch (F : List Gate) (L : List Nat) (ρ : Mask → Mask) (n : Nat) : Prop where
  lin : Lin ρ
  outside : ∀ i ∈ positions, i ∉ L → ∀ x, localTo i x → ρ x = x
  pureImage : ∀ x ∈ stage F, singleLane (ρ x)
  noFullOn : ∀ i ∈ positions, i ∈ L → ∀ x, localTo i x → ρ x ≠ stripe i
  prep : ∃ (K : Word) (P : Bundle.Plan), K.Nodup ∧ K ⊆ stage F ∧ K ⊆ F.map val ∧
    (∀ x ∈ K, x ≠ 0 ∧ ∃ i ∈ positions, i ∈ L ∧ localTo i x) ∧
    Build [] P ∧ Bundle.totalCost P ≤ K.length ∧
    (∀ x ∈ K ++ inputs, ρ x ∈ top P) ∧ Repair P ρ n

theorem batchNil (p : Valid F) : Batch F [] id 0 := by
  refine ⟨⟨fun _ _ => rfl,fun _ _ _ => rfl⟩,fun _ _ _ _ _ => rfl,?_,by simp,
    [],⟨[],fun _ => []⟩,by simp,by simp,by simp,by simp,emptyBuild,by decide,?_,?_⟩
  · intro x m
    by_cases z : x = 0
    · rw [z];decide
    obtain ⟨i,u,v⟩ := Lens.someLane z
    exact laneOf u ((stageInfo p.fr).2.2.1 _ m i u v)
  · intro x h
    exact List.mem_cons_of_mem _ ((stageInfo emptyBuild.fr).1 (by simpa using h))
  intro R c _ out
  exact ⟨R,⟨c.wf,c.fr,c.ready,fun _ s _ hx => out _ s _ hx⟩,by omega⟩

theorem Batch.addOne (q : Batch F L ρ n) (p : Valid F) (ts : t ∈ positions) (nl : t ≠ 7)
    (fresh : t ∉ L) (lx : localTo t X) (mx : X ∈ stage F) (nz : X ≠ 0) :
    ∃ τ, Batch F (t::L) τ (5+n) ∧ τ X = 0 ∧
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
  refine ⟨τ,⟨(linearProj ts lx f).merge q.lin,?_,?_,?_,?_⟩,?_,far⟩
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

theorem Batch.ready (q : Batch F L ρ n) (p : Valid F) :
    ∃ P, Build [] P ∧ Images F P ρ ∧ Repair P ρ n ∧ Bundle.totalCost P ≤ kept F := by
  obtain ⟨K,P,nd,sub,gate,_,b,cost,seen,fix⟩ := q.prep
  obtain ⟨Q,c,inc,u,k⟩ := skipStage p p.ok.1 (List.Subset.refl _) q.lin.linear q.pureImage sub b seen
  have cap : K ⊆ (F.filter (fun g => K.contains (val g))).map val := by
    intro x z
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (gate z)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr z⟩)
  have := subLen nd cap;rw [List.length_map] at this
  exact ⟨Q,c,fun _ m => u _ ((stageInfo p.fr).2.1 m) m,
    fun _ h v => fix _ h (List.Subset.trans inc v),by unfold kept;omega⟩


/-- One nonzero stage mask on each selected ordinary stripe. -/
def Roster (F : List Gate) (M : List (Nat × Mask)) :=
  (M.map Prod.fst).Nodup ∧ ∀ w ∈ M, w.1 ∈ positions ∧ w.1 ≠ 7 ∧
    localTo w.1 w.2 ∧ w.2 ∈ stage F ∧ w.2 ≠ 0

variable {M : List (Nat × Mask)}
theorem Roster.batch (p : Valid F) (d : Roster F M) :
    ∃ ρ, Batch F (M.map Prod.fst) ρ (5*M.length) ∧ ∀ w ∈ M, ρ w.2 = 0 := by
  induction M with
  | nil => exact ⟨id,by simpa using batchNil p,by simp⟩
  | cons v M ih =>
    obtain ⟨nd,law⟩ := d
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ts,nl,lx,mx,nz⟩ := law _ List.mem_cons_self
    obtain ⟨ρ,q,e⟩ := ih ⟨nd,fun _ m => law _ (List.mem_cons_of_mem _ m)⟩
    obtain ⟨τ,b,z,k⟩ := q.addOne p ts nl fresh lx mx nz
    refine ⟨τ,by rw [List.map_cons,List.length_cons,show 5*(M.length+1) = 5+5*M.length by omega];exact b,?_⟩
    intro w h
    rcases List.mem_cons.mp h with rfl|h
    · exact z
    obtain ⟨a,_,u,_⟩ := law _ (List.mem_cons_of_mem _ h)
    have ne : w.1 ≠ v.1 := fun y => fresh (y ▸ (show w.1 ∈ M.map Prod.fst from List.mem_map_of_mem h))
    exact (k _ a ne _ u).trans (e _ h)

theorem Roster.cost (floor : Floor88) (p : Valid F) (d : Roster F M)
    (cov : ∀ x, Foreign F x → x ∈ M.map Prod.snd) :
    ∃ ρ, Lin ρ ∧ (∀ w ∈ M, ρ w.2 = 0) ∧
      88 + (F.filter (freeMap F ρ)).length ≤ F.length + 5*M.length := by
  obtain ⟨ρ,q,zero⟩ := d.batch p
  obtain ⟨P,b,im,fix,c⟩ := q.ready p
  have vanishAll (j) (a) (m : a ∈ arrivals F j) : ρ (Portals.signal F a) = 0 := by
    have arm (x) (l : x = a.2.1 ∨ x = a.2.2) : ρ (rawIn F a.1 x) = 0 := by
      by_cases eq : rawIn F a.1 x = 0
      · rw [eq,q.lin.zero]
      have v := cov _ ⟨eq,j,a,m,by rcases l with rfl|rfl;exact .inl rfl;exact .inr rfl⟩
      obtain ⟨w,k,y⟩ := List.mem_map.mp v
      exact y ▸ zero _ k
    unfold Portals.signal Flow.incoming
    rw [q.lin.linear,arm _ (.inl rfl),arm _ (.inr rfl)];rfl
  have al : Aligned F ρ := by
    intro x m n i s j t v w _
    exact (q.lin.fit p (vanishAll _) s rfl m n v).trans (q.lin.fit p (vanishAll _) t rfl m n w).symm
  have edge : Border F ρ P := by
    intro g mg _ i a x e n _ ne
    obtain ⟨o,v⟩ := parents p mg
    obtain ⟨w,y⟩ := p.closed _ mg _ a.1 a.2.1
    exact (ne (q.lin.fit p (vanishAll _) a.1 rfl (by rcases e with rfl|rfl <;> assumption) n
      (by rcases e with rfl|rfl <;> assumption))).elim
  obtain ⟨Q,h,inc,_,_,ready,cost⟩ := relayRun p q.lin.linear al edge b im p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost Q + (F.filter (freeMap F ρ)).length + kept F ≤
    Bundle.totalCost P + F.length at cost
  have paid : Paid Q ρ := by
    intro i a x k
    have v := (q.lin.comm i a x).trans (congrArg ρ (Lens.dest a k))
    rw [← v]
    exact (ready _ (p.ok.2 _ (RankEdit.over i a k))).get i ⟨a,selected k,fun _ => v⟩
  obtain ⟨S,u,r⟩ := fix Q h inc paid
  have := floor u
  exact ⟨ρ,q.lin,zero,by omega⟩

end
end MC.Cut.Strip.Fold.Triad.Drop
