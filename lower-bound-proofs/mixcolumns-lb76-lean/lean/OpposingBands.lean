import MutualStripe
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
def Locked (F : List Gate) (i j : Nat) (X : Mask) :=
  Fold.Band F i j X ∧ ¬Forked F i ∧ ∀ g, dualPick F g → val g &&& stripe j = X

theorem forceBand (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95)
    (s : Triple.Pair i j) (v : i ∉ branchBlocks F) : ∃ X, Locked F i j X := by
  have ma : i ∈ affected F := (threeAt95 p l q).2.1 (by
    have a : i=0 ∨ i=3 := s.imp And.left And.left
    rcases a with rfl|rfl <;> decide)
  have no : ¬(¬Single F (atBlock i) ∨ Forked F i) := fun h =>
    v (List.mem_filter.mpr ⟨ma,decide_eq_true h⟩)
  obtain ⟨_,d,X,mx,nx,w⟩ := Fold.straightOf p.valid i no
  obtain ⟨t,a,b⟩ := laneStage p.valid mx nx
  have u : Bridge.Uniform F i t X := ⟨a,b,mx,nx,w⟩
  obtain ⟨g,h,_⟩ := mutual95 p l q
  have jt := ((importStripe p.valid h s).2.2 _ _ u).1
  subst t
  exact ⟨X,⟨a,b,mx,nx,d,w⟩,fun h => no (.inr h),fun _ m => ((importStripe p.valid m s).2.2 _ _ u).2⟩

theorem forced95 (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95) :
    (∃ X, Locked F 0 3 X) ∨ (∃ Y, Locked F 3 0 Y) := by
  by_cases z : 0 ∈ branchBlocks F
  · have n := (at95 p.valid l q).2.1
    have a : 3 ∉ branchBlocks F := by
      intro v
      have := subLen (xs:=[0,3]) (ys:=branchBlocks F) (by decide) (by simp [z,v])
      simp at this;omega
    exact .inr (forceBand p l q (.inr ⟨rfl,rfl⟩) a)
  exact .inl (forceBand p l q (.inl ⟨rfl,rfl⟩) z)

theorem mutualMask (p : Valid F) (h : dualPick F g)
    (a : Locked F 0 3 x) (b : Locked F 3 0 y) :
    val g = x ^^^ y ^^^ (val g &&& stripe 7) := by
  have k := a.2.2 _ h
  have j := b.2.2 _ h
  have mw : val g ∈ wires F := tailVal (List.mem_map_of_mem h.1)
  have n := (importStripe p h (.inl ⟨rfl,rfl⟩)).1
  obtain ⟨i,u,t,r⟩ := (pickedFacts (.inl rfl) h.2.1).2.2
  obtain ⟨v,z,e,w⟩ := (pickedFacts (.inr rfl) h.2.2).2.2
  have l := a.1.part p u (beq_iff_eq.mp t) mw n (decide_eq_true (.inl r))
  have d := b.1.part p z (beq_iff_eq.mp e) mw n (decide_eq_true (.inl w))
  have cap : Lens.window i &&& Lens.window v = stripe 7 :=
    (by
      have table : ∀ i ∈ positions, ∀ v ∈ positions, block i = 0 → block v = 3 →
        Lens.window i &&& Lens.window v = stripe 7 := by native_decide
      exact table i u v z (beq_iff_eq.mp t) (beq_iff_eq.mp e))
  have d03 : stripe 0 &&& stripe 3 = 0 := by decide
  have d07 : stripe 0 &&& stripe 7 = 0 := by decide
  have d37 : stripe 3 &&& stripe 7 = 0 := by decide
  rcases l with l|l <;> rcases d with d|d <;> unfold Flow.rest seeAt at l d <;> bv_decide

theorem lockedPair95 (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95)
    (n : 0 ∉ branchBlocks F) (s : 3 ∉ branchBlocks F) :
    ∃ X Y, Locked F 0 3 X ∧ Locked F 3 0 Y ∧
      ∀ g, dualPick F g → val g = X ^^^ Y ^^^ (val g &&& stripe 7) := by
  obtain ⟨X,a⟩ := forceBand p l q (.inl ⟨rfl,rfl⟩) n
  obtain ⟨Y,b⟩ := forceBand p l q (.inr ⟨rfl,rfl⟩) s
  exact ⟨X,Y,a,b,fun _ h => mutualMask p.valid h a b⟩

#print axioms forced95
#print axioms lockedPair95
end
end MC.Cut.Strip.Fold.Triad.TwoGap
