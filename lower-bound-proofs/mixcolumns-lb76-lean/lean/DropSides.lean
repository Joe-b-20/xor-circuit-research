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

def Light (F : List Gate) (s : Nat) :=
  Bridge.DoubleEntry F s ∨ (∃ w Y, Bridge.Uniform F s w Y) ∨ Bridge.Triangle F s

theorem lightTriangle (p : Valid F) (ind : Independent3 F) (b0 : Uniform F r t X)
    (tn : t ≠ 7) (non : ∃ a, a ∈ arrivals F r)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s) (tr : Bridge.Triangle F s) :
    Charge F 10 := by
  obtain ⟨d,l⟩ := non
  obtain ⟨pure,⟨w,wp,ins⟩,ng,tri⟩ := tr
  obtain ⟨a,b,c,h,z⟩ := tri
  have fa : a ∈ arrivals F s := by simp [h]
  have fb : b ∈ arrivals F s := by simp [h]
  have fc : c ∈ arrivals F s := by simp [h]
  have w1 : Portals.signal F c = Portals.signal F a ^^^ Portals.signal F b := by bv_decide
  have rgt (v) (m : v ∈ arrivals F s) : Portals.signal F v = Portals.signal F a ∨
      Portals.signal F v = Portals.signal F b ∨ Portals.signal F v = Portals.signal F a ^^^ Portals.signal F b := by
    simp only [h,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr w1)
  have all (j) (v) (m : v ∈ arrivals F j) : Portals.signal F v = X ∨
      Portals.signal F v = Portals.signal F a ∨ Portals.signal F v = Portals.signal F b ∨
      Portals.signal F v = Portals.signal F a ^^^ Portals.signal F b := by
    rcases cov _ _ m with e|e
    · exact .inl (b0.imports _ (e ▸ m))
    exact .inr (rgt _ (e ▸ m))
  have fx : Foreign F X := (b0.imports _ l) ▸ RankEdit.Pair.stageForeign p l ((b0.imports _ l).symm ▸ b0.st)
  have fm (v) (m : v ∈ arrivals F s) := RankEdit.Pair.stageForeign p m (pure _ m)
  have q : Data F t w X (Portals.signal F a) (Portals.signal F b) := by
    refine ⟨p,b0.pos,wp,b0.lane,ins _ fa,ins _ fb,fx,fm _ fa,fm _ fb,
    w1 ▸ fm _ fc,RankEdit.Pair.force ind ?_,all⟩
    rintro x ⟨ne,j,v,m,u⟩
    have st : Portals.signal F v ∈ stage F := by
      rcases cov _ _ m with e|e
      · rw [b0.imports v (e ▸ m)];exact b0.st
      exact pure _ (e ▸ m)
    rw [RankEdit.Pair.stageArm p m st ne u];exact all _ _ m
  
  have hh := h
  have n := tn
  by_cases h : w = 7
  · subst w
    obtain ⟨ρ,P,l,g,u,img,d,pr⟩ := injectOne p b0.pos n b0.lane b0.st q.fx.1
    have m : a ∈ arrivals F s := by simp [hh]
    have sol : Solo F s ρ := by
      refine ⟨district p ins m,ng,l.toLin,
        fun _ e => l.outside _ (other b0.pos wp n e),?_⟩
      intro j ne v mv
      have e := (cov _ _ mv).resolve_right ne
      rw [b0.imports _ (e ▸ mv),g]
    have z := save1 p q.fx g
    exact sol.finish (N:=6) u img d m (.inl ⟨by decide,by simp [hh]⟩) (by omega)
  by_cases eq : t = w
  · subst w;exact sameOrdinary q n
  exact distinctOrdinary q n h eq


/-- No reader count, fork restriction, richness, or routed budget is required. -/
theorem lightSide (floor : Floor88) (p : Valid F) (ind : Independent3 F) (l : F.length ≤ 77)
    (b0 : Uniform F r t X) (non : ∃ a, a ∈ arrivals F r)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s) (light : Light F s) : t = 7 := by
  apply Classical.byContradiction;intro tn
  rcases light with ⟨a,h⟩|⟨w,Y,d⟩|tr
  · have m : a ∈ arrivals F s := by rw [h.1];simp
    obtain ⟨b,f⟩ := non
    have fx : Foreign F X := (b0.imports _ f) ▸ RankEdit.Pair.stageForeign p f
      ((b0.imports _ f).symm ▸ b0.st)
    obtain ⟨d,_,_⟩ := RankEdit.Pair.doubleShape p ind b0.st fx m (by
      intro j v mv
      rcases cov _ _ mv with e|e
      · exact .inr (b0.imports _ (e ▸ mv))
      exact .inl (List.mem_singleton.mp (h.1 ▸ (show v ∈ arrivals F s from e ▸ mv))))
    obtain ⟨_,fy,fz,xy,nd⟩ := d
    obtain ⟨u,up,y⟩ := laneStage p h.2.2.2.1 fy.1
    obtain ⟨v,vp,z⟩ := laneStage p h.2.2.2.2.1 fz.1
    have diff : u ≠ v := by
      intro eq;subst v
      exact nonstage (arrival.mp m).2.1 (keepAll (arrival.mp m).1 h.2.2.2.1 h.2.2.2.2.1
        (laneOf up ((Ripple.oneSpace u).add y z)) p.ok.1 p.fr)

    apply discharge (s:=s) (t:=t) (u:=u) (v:=v) (X:=X) (Y:=a.2.1) (Z:=a.2.2) (F:=F) floor _ l
    refine ⟨p,b0.pos,up,vp,diff,tn,b0.lane,y,z,fx,fy,fz,xy,
      fun e => nd (.inr (.inl e.symm)),?_,?_⟩
    · intro j mj;rw [h.1] at mj;rw [List.mem_singleton.mp mj,h.2.2.1];rfl
    intro j e q mq;exact b0.imports _ (((cov _ _ mq).resolve_right e) ▸ mq)
  · apply RankEdit.Pair.noUniformPair p ind b0.st d.st
    intro j a m
    rcases cov _ _ m with e|e
    · exact .inl (b0.imports _ (e ▸ m))
    exact .inr (d.imports _ (e ▸ m))
  obtain ⟨P,b,c⟩ := lightTriangle p ind b0 tn non cov tr
  have := floor b;omega

/-- A straight side and a partner of one of the three smallest shapes
    cannot coexist. At 76 gates this works even with both stripes empty. -/
theorem noLightAt (e : Earlier) (p : Valid F) (l : F.length ≤ 77)
    (slack : Rich F ∨ F.length ≤ 76) (b : Fold.Band F r t X) (nf : ¬Forked F r)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s) (light : Light F s) : False := by
  have ind := (e.rank p (by omega)).resolve_right
    (fun h => by have := RankEdit.Pair.pairCase78 p h; omega)
  have c : Cases F r s t X := by
    refine ⟨slack,cov,nf,b.pos,b.lane,b.st,b.count,b.imports,?_,?_⟩
    · have eq : buyers F X = chargedArms F X := by
        unfold buyers chargedArms;congr 1;funext g
        apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];rfl
      rw [eq];exact e.arms b p
    rcases light with h|⟨w,Y,u⟩|h
    · exact .inl h
    · exact .inr (.inr ⟨Y,u.st,u.imports⟩)
    exact .inr (.inl h)
  by_cases tt : t = 7
  · subst t;exact sevenCase e.cost p ind c l
  exact ordinary e.cost p ind c l tt
end
end MC.Cut.Strip.Fold.Triad.Drop
