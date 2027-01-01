import DropDeliver
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- On an ordinary stripe, buy at most six requests or erase all mixed gates. -/
theorem discharge (floor : Floor88) (data : DuoData F s t u v X Y Z)
    (l : F.length ≤ 77) : False := by
  have p := data.ok
  have heavy := data.demand floor l
  have op := heavy.1
  have ne := heavy.2.1
  let k := shared s u v
  have ks := keyIn s u v
  obtain ⟨f,dotx,P,b,tx,ims,global,cost⟩ := five p data.tp data.lx (RankEdit.Pair.present p data.fx) data.fx.1
  let ρ := project t X f
  have lin : Lin ρ := linearProj data.tp data.lx f
  have kill : ρ X = 0 := by simp [ρ,project,dotx]
  have pr := price t data.tp data.nl (nib t X) f global
  rw [spreadEq data.tp data.lx] at pr
  change bill ρ ≤ 5 at pr
  have delta : Delta P ρ := by
    intro x;unfold ρ project;split
    · rw [show x ^^^ X ^^^ x = X by bv_decide];exact tx
    rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self
  have al := data.aligned lin kill
  have full : ∀ j ∈ positions, block j ≠ s → ∀ x ∈ wires F, x ∉ stage F →
      usedAt F j x → seeAt j (ρ x) = ρ x := by
    intro j pos e x m n ux;apply lin.fit p _ pos rfl m n ux
    intro a ma;rw [data.others _ e _ ma,kill]
  have q : Setting F ρ s k := ⟨p,lin,al,ks,
    fun _ m d _ a => (privateMix p lin al ks full m d).2 _ a.1 a.2.1⟩
  have edge : Edge F ρ s k P := by
    intro g mg ng i h x side n w neq
    obtain ⟨m,m'⟩ := parents p mg
    obtain ⟨z,z'⟩ := p.closed _ mg _ h.1 h.2.1
    have mx : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
    have ux : usedAt F i x := by rcases side with rfl|rfl <;> assumption
    have eq : block i = s := Classical.byContradiction fun no => neq (full _ h.1 no x mx n ux)
    have m1 : splitUse F s ρ (seeAt i (ρ x)) := ⟨_,h.1,eq,_,mx,n,ux,w,neq,rfl⟩
    by_cases e : seeAt i (ρ x) ∈ top P
    · exact .inl e
    exact .inr ⟨eq,(data.cross kill m1
      (fun v => e (v.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))).2.1⟩
  have credit := save1 p data.fx kill
  by_cases small : (mix F ρ s k).length ≤ 5
  · obtain ⟨A,one⟩ := exception op rfl data.tp ne data.lx f
    obtain ⟨Q,w,inc,ax,cover,amt⟩ := buyMixAny (s:=s) (k:=k) p lin al ks b A
    have exc : Exceptions Q ρ s k := by
      intro i u e x m lc
      have eq : ρ x = A := one i u e x m lc
      rw [eq];exact ax (eq ▸ lc)
    obtain ⟨R,c1,inc1,pay,rate⟩ := q.getPaid w (fun _ m => inc (ims _ m)) (edge.lift inc) cover exc
    obtain ⟨S,ok,c2⟩ := single delta R c1 (List.Subset.trans inc inc1) pay
    have := floor ok;omega
  obtain ⟨R,c1,inc1,pay,rate⟩ := q.trimCost b ims edge
  obtain ⟨S,c2,inc2,pay2,rate2⟩ := restoreBlock (f:=f) c1 op rfl data.tp ne data.lx pay
  obtain ⟨T,ok,c3⟩ := single delta S c2 (List.Subset.trans inc1 inc2) pay2
  have := floor ok;omega

theorem ordinary (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (c : Cases F r s t X) (l : F.length ≤ 77) (nl : t ≠ 7) : False := by
  obtain ⟨a,h,d,_,_,u,up,v,vp,diff,y,z,_⟩ := lastCase floor p ind c l
  obtain ⟨fx,fy,fz,xy,nd⟩ := d
  have data : DuoData F s t u v X a.2.1 a.2.2 := by
    refine ⟨p,c.first,up,vp,diff,nl,c.x,y,z,fx,fy,fz,xy,
      fun e => nd (.inr (.inl e.symm)),?_,?_⟩
    · intro j mj;rw [h.1] at mj;rw [List.mem_singleton.mp mj,h.2.2.1];rfl
    intro j n q mq;exact c.left _ (((c.cov _ _ mq).resolve_right n) ▸ mq)
  exact discharge floor data l

end
end MC.Cut.Strip.Fold.Triad.Drop
