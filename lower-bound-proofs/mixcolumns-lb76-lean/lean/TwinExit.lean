import TwinLow
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
variable {X : Mask}

theorem exitParts (p : Valid F) (ij : Triple.Pair i j) (b : Locked F i j X)
    (m : g ∈ F) (u : Core.reaches F (Core.singleBlock i) (val g)) (n : val g ∉ stage F)
    (a : nib j g.1 = nib j g.2) (c : nib j g.1 ≠ 0) :
    g.1 &&& stripe j = X ∧ g.2 &&& stripe j = X := by
  have eq := MC.Cut.extract j b.1.pos _ _ a
  have k : g.1 &&& stripe j ≠ 0 := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib stripe at * <;> bv_decide
  have d : g.2 &&& stripe j ≠ 0 := eq ▸ k
  obtain ⟨l,r⟩ := Core.follow m u
  obtain ⟨v,w⟩ := Flow.parents p m
  have f : Bridge.Uniform F i j X := ⟨b.1.pos,b.1.lane,b.1.st,b.1.ne,b.1.imports⟩
  by_cases y : g.1 ∈ stage F
  · have no : g.2 ∉ stage F := by
      intro z
      obtain ⟨t,x,h,q⟩ := u
      have := stageDisjoint p m (charged x (decide_eq_true (.inl q)) n) y z
      bv_decide
    have px := Twinned.read p ij f w no r d
    exact ⟨eq.trans px,px⟩
  have px := Twinned.read p ij f v y l k
  exact ⟨px,eq.symm.trans px⟩

theorem exitCollision (p : Valid F) (ij : Triple.Pair i j) (b : Locked F i j X)
    (m : g ∈ F) (u : Core.reaches F (Core.singleBlock i) (val g)) (n : val g ∉ stage F)
    (a : nib j g.1 = nib j g.2) (c : nib j g.1 ≠ 0) (h : X.getLsbD t) :
    ∃ k, (k,g) ∈ Trail.collide F i t := by
  obtain ⟨l,r⟩ := exitParts p ij b m u n a c
  obtain ⟨s,y,v,w⟩ := u
  have q := charged (g:=g) y (decide_eq_true (.inl w)) n
  have d := (blockPlace F (val g) s).trans (beq_iff_eq.mp v)
  have off := (Twinned.district p ij b.1).invisible (List.mem_filter.mp q).1 d
  have enter (x : Mask) (n : x &&& stripe j = X) : x.getLsbD t ∧ (stripe j).getLsbD t :=
    Bool.and_eq_true_iff.mp (by rw [←BitVec.getLsbD_and,n];exact h)
  have o := congrArg (fun x : Mask => x.getLsbD t) off
  have away : awayAt (place F (val g) s) t := by simpa [awayAt,(enter _ l).2] using o
  exact ⟨_,List.mem_filter.mpr ⟨localMem.mpr ⟨m,q,d,away⟩,
    Bool.and_eq_true_iff.mpr ⟨(enter _ l).1,(enter _ r).1⟩⟩⟩

theorem exitUnique (p : Valid F) (ij : Triple.Pair i j) (b : Locked F i j X)
    (m : g ∈ F) (u : Core.reaches F (Core.singleBlock i) (val g)) (n : val g ∉ stage F)
    (a : nib j g.1 = nib j g.2) (c : nib j g.1 ≠ 0)
    (w : h ∈ F) (v : Core.reaches F (Core.singleBlock i) (val h)) (r : val h ∉ stage F)
    (d : nib j h.1 = nib j h.2) (e : nib j h.1 ≠ 0) : g = h := by
  obtain ⟨t,k⟩ := bitOf b.1.ne
  obtain ⟨x,y⟩ := exitCollision p ij b m u n a c k
  obtain ⟨z,j⟩ := exitCollision p ij b w v r d e k
  have inc : entries F i t ⊆ arrivals F i := fun _ f => (fromEntry p f).1
  have bound := subLen (xs:=entries F i t) (((slotsDistinct p).filter _).filter _) inc
  have eq := conservation p b.2.1 t
  rw [b.1.count] at bound
  apply Classical.byContradiction; intro ne
  have := subLen (xs:=[(x,g),(z,h)]) (ys:=Trail.collide F i t)
    (by simp [ne]) (by simp [y,j])
  simp only [List.length_cons,List.length_nil] at this;omega
#print axioms exitUnique
end
end MC.Cut.Strip.Fold.Triad.TwoGap
