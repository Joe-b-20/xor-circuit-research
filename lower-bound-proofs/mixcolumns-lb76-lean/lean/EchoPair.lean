import EchoLive
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

theorem hasEdge (p : PathCase F) (a : 3 ≤ repeats F) :
    ∃ g ∈ Routes.shared F, touches F g := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,u,v⟩ := p
  apply Classical.byContradiction;intro n
  have e : Flow.starts F = Routes.shared F := by
    apply List.filter_eq_self.mpr
    intro g m
    exact decide_eq_true (fun k => n ⟨g,m,k⟩)
  rw [e] at u
  omega

theorem seesKey (q : Exact F T r) (o : Oriented F T g i j) :
    seeAt j T = T := by
  have v := q.contains o.1 o.2.1
  have e := o.2.2.2.2.2.2
  unfold seeAt at e ⊢;bv_decide

structure Neighbours (F : List Gate) (j : Nat) (h g : Gate) : Prop where
  next : Child h g
  distinct : val h ≠ val g
  before : val h ∈ band F j
  after : val g ∈ band F j

theorem pairHere (q : Exact F T r) (m : g ∈ Routes.shared F) (a : touches F g) :
    ∃ j ∈ positions, seeAt j T = T ∧ ∃ h, Neighbours F j h g := by
  obtain ⟨l,n⟩ := sharedMem.mp m
  obtain ⟨h,b,e,y⟩ := a
  obtain ⟨i,j,v⟩ := orient q l n
  have p := align q v b e y
  have u := p.2.2.2.1
  have hp := seesKey q p
  have placeOK : region (place F (val h) j) j := by
    rw [place];split
    next t => exact .inr ⟨t.1,rfl⟩
    exact .inl rfl
  refine ⟨_,(List.mem_filter.mp u).1,hp,h,y,?_,member.mpr ⟨h,b,e,⟨_,u,.inl rfl⟩,rfl⟩,
    member.mpr ⟨g,l,n,⟨_,v.2.2.2.1,placeOK⟩,rfl⟩⟩
  intro d
  have z := sameGate q.valid.fr l b d
  subst h
  exact irreflexive q.valid l y

def Separated (F H : List Gate) (j : Nat) (h g : Gate) :=
  Neighbours F j h g ∧ ∃ a b, Response F H j (val h) a ∧ Response F H j (val g) b ∧
    1 ≤ wt (goals j) a ∧ 1 ≤ wt (goals j) b ∧ 2 ≤ wt (goals j) (plus a b) ∧
    ∀ d k, Link F H j silent d k →
      2 ≤ paid F H j d + wt (goals j) (plus (plus a b) k)

theorem paired (p : PathCase F) (a : 3 ≤ repeats F) (q : Exact F T r)
    (w : Prepared F T H) :
    ∃ j ∈ positions, seeAt j T = T ∧ ∃ h g, Separated F H j h g := by
  obtain ⟨g,m,y⟩ := hasEdge p a
  obtain ⟨j,s,v,h,b⟩ := pairHere q m y
  have c := system q w s v
  obtain ⟨u,l⟩ := c.assign (unitAt (val h)) silent
  obtain ⟨z,o⟩ := c.assign (unitAt (val g)) silent
  have e := twoWt b.before b.after b.distinct
  have t := Linked.sum l o
  refine ⟨j,s,v,h,g,b,u,z,l,o,Nat.le_trans (oneWt b.before) (c.bound l),
    Nat.le_trans (oneWt b.after) (c.bound o),Nat.le_trans e (c.bound t),?_⟩
  intro d k r
  exact Nat.le_trans e (c.code.distance (Linked.sub (runAdd t r) c.orig))

end
end MC.Cut.Strip.Echo
