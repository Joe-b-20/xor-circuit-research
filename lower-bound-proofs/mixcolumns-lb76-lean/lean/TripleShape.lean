import OneGain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}

def changedLive (M : Mask) (g : Gate) : Bool :=
  decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0 ∧ (g.1 &&& M ≠ g.1 ∨ g.2 &&& M ≠ g.2))

def hasParents (g : Gate) (u v : Mask) := (g.1 = u ∧ g.2 = v) ∨ (g.1 = v ∧ g.2 = u)

theorem hasParents.eq (k : hasParents g x y) : val g = x ^^^ y := by
  rcases k with ⟨s,t⟩|⟨s,t⟩ <;> unfold val <;> rw [s,t]
  exact BitVec.xor_comm _ _

def exterior (M x : Mask) := x ^^^ (x &&& M)

structure TripleShape (F : List Gate) (M : Mask) (a b c : Gate) : Prop where
  liveB : changedLive M b
  liveC : changedLive M c
  mix : ∃ u ∈ stage F, ∃ t ∈ stage F, hasParents a u t ∧ u &&& M = u ∧
    u ≠ 0 ∧ t &&& M = 0 ∧ t ≠ 0
  next : ∃ x ∈ stage F, hasParents b (val a) x ∧ x &&& M = x
  last : ∃ y ∈ stage F, (hasParents c (val a) y ∨ hasParents c (val b) y) ∧ y &&& M = y
  same : exterior M (val a) ≠ 0 ∧ exterior M (val b) = exterior M (val a) ∧
    exterior M (val c) = exterior M (val a)

theorem acrossRun (p : Valid F) (B : Nat → Bool) :
    containsAll (stage F) (F.filter (across F whole B)) := by
  let D := fun x => x ∉ stage F ∧ reaches F B x ∧ reaches F (complement B) x
  have e : across F whole B = fun g => decide (D (val g)) := by
    funext g
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,acrossIff]
  rw [e]
  apply (subRun (F:=F) (stage F) D (stageInfo p.fr).1 _ (List.Subset.refl F) p.ok.1).1
  intro g m h
  obtain ⟨l,r⟩ := follow m h.2.1
  obtain ⟨u,v⟩ := follow m h.2.2
  constructor
  · by_cases t : g.1 ∈ stage F
    · exact .inr t
    exact .inl ⟨t,l,u⟩
  by_cases t : g.2 ∈ stage F
  · exact .inr t
  exact .inl ⟨t,r,v⟩

theorem acrossNz (p : Valid F) (u : across F whole B g) : val g ≠ 0 := by
  obtain ⟨j,h,_⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp u).1
  exact Flow.nonzero p h

theorem inactiveStage (p : Valid F) (w : Window B M) (u : g.1 ∈ stage F) (v : g.2 ∈ stage F) :
    ¬changedLive M g := by
  intro live
  obtain ⟨l,r,t⟩ := of_decide_eq_true live
  have a := (stageProject p w (List.mem_cons_of_mem _ u)).resolve_left l
  have b := (stageProject p w (List.mem_cons_of_mem _ v)).resolve_left r
  exact t.elim (fun k => k a) (fun k => k b)

private theorem twoLive (p : Valid F) (w : Window B M)
    (run : containsAll (stage F) L) (cap : L.length ≤ 3)
    (live : 2 ≤ (L.filter (changedLive M)).length) :
    ∃ a b c, L = [c,b,a] ∧ changedLive M b ∧ changedLive M c := by
  have d := List.length_filter_le (changedLive M) L
  match L with
  | [] | [_] | _::_::_::_::_ => simp at * <;> omega
  | [b,a] =>
    have da := inactiveStage p w (g:=a) run.2.2.1 run.2.2.2.1
    rw [List.filter_cons,List.filter_cons,if_neg da] at live
    split at live <;> simp at live
  | [c,b,a] =>
    have da := inactiveStage p w (g:=a) run.2.2.2.2.1 run.2.2.2.2.2.1
    refine ⟨a,b,c,rfl,?_⟩
    rw [List.filter_cons,List.filter_cons,List.filter_cons,if_neg da] at live
    split at live <;> split at live <;> simp_all

theorem liveChild (p : Valid F) (w : Window B M) (h : changedLive M b)
    (nz : val b ≠ 0) (l : b.1 ∈ val a :: stage F) (r : b.2 ∈ val a :: stage F) :
    (∃ x ∈ stage F, hasParents b (val a) x ∧ x &&& M = x) ∧
    val a &&& M ≠ 0 ∧ val a &&& M ≠ val a := by
  obtain ⟨q,v,k⟩ := of_decide_eq_true h
  rcases List.mem_cons.mp l with s|s <;> rcases List.mem_cons.mp r with t|t
  · exact (nz (by unfold val;rw [s,t];bv_decide)).elim
  · have e := (stageProject p w (List.mem_cons_of_mem _ t)).resolve_left v
    rw [s] at q k
    exact ⟨⟨_,t,.inl ⟨s,rfl⟩,e⟩,q,k.resolve_right (fun h => h e)⟩
  · have e := (stageProject p w (List.mem_cons_of_mem _ s)).resolve_left q
    rw [t] at v k
    exact ⟨⟨_,s,.inr ⟨rfl,t⟩,e⟩,v,k.resolve_left (fun h => h e)⟩
  exact (inactiveStage p w s t h).elim

theorem mixedPair (p : Valid F) (w : Window B M)
    (f : a.1 ∈ stage F) (h : a.2 ∈ stage F) (l : val a &&& M ≠ 0)
    (k : val a &&& M ≠ val a) :
    ∃ u ∈ stage F, ∃ t ∈ stage F, hasParents a u t ∧ u &&& M = u ∧
      u ≠ 0 ∧ t &&& M = 0 ∧ t ≠ 0 := by
  unfold val at l k
  rcases stageProject p w (List.mem_cons_of_mem _ f) with u|u <;>
    rcases stageProject p w (List.mem_cons_of_mem _ h) with v|v
  · exfalso;apply l;bv_decide
  · exact ⟨_,h,_,f,.inr ⟨rfl,rfl⟩,v,by bv_decide,u,by bv_decide⟩
  · exact ⟨_,f,_,h,.inl ⟨rfl,rfl⟩,u,by bv_decide,v,by bv_decide⟩
  exfalso;apply k;bv_decide

theorem threeShape (p : Least F) (w : Window B M) (cap : bridges F B ≤ 3)
    (live : 2 ≤ ((F.filter (across F whole B)).filter (changedLive M)).length) :
    ∃ a b c, F.filter (across F whole B) = [c,b,a] ∧ TripleShape F M a b c := by
  have r := acrossRun p.valid B
  obtain ⟨a,b,c,e,hb,hc⟩ := twoLive p.valid w r cap live
  refine ⟨a,b,c,e,?_⟩
  have mb : across F whole B b :=
    (List.mem_filter.mp (show b ∈ F.filter (across F whole B) by simp [e])).2
  have mc : across F whole B c :=
    (List.mem_filter.mp (show c ∈ F.filter (across F whole B) by simp [e])).2
  rw [e] at r
  obtain ⟨l,u,lb,ub,la,ua,_⟩ := r
  obtain ⟨⟨x,sx,d,hx⟩,z,n⟩ := liveChild (a:=a) p.valid w hb (acrossNz p.valid mb) lb ub
  have eqb := d.eq
  have q : ∃ y ∈ stage F, (hasParents c (val a) y ∨ hasParents c (val b) y) ∧ y &&& M = y := by
    have f := (acrossIff.mp mc).1
    have t := acrossNz p.valid mc
    have left : c.1 ∈ val a :: stage F ∧ c.2 ∈ val a :: stage F ∨
        c.1 ∈ val b :: stage F ∧ c.2 ∈ val b :: stage F := by
      simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.mem_cons] at l u
      rcases l with l|l|l <;> rcases u with u|u|u
      all_goals try solve | simp only [List.mem_cons,l,u,true_or,or_true,true_and,and_true]
      all_goals exfalso;apply f;rw [show val c = x by unfold val;rw [l,u,eqb];bv_decide];exact sx
    rcases left with ⟨m,q⟩|⟨m,q⟩
    · obtain ⟨y,b,v,w⟩ := (liveChild p.valid w hc t m q).1
      exact ⟨y,b,.inl v,w⟩
    obtain ⟨y,b,v,w⟩ := (liveChild p.valid w hc t m q).1
    exact ⟨y,b,.inr v,w⟩
  refine ⟨hb,hc,mixedPair p.valid w la ua z n,⟨x,sx,d,hx⟩,q,?_⟩
  obtain ⟨y,_,ey,hy⟩ := q
  unfold exterior
  rcases ey with ey|ey <;> rw [ey.eq,eqb] <;> bv_decide

#print axioms threeShape
end
end MC.Cut.Strip.Fold.Triad.Core
