import JointCone
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
def dualPick (F : List Gate) (g : Gate) := g ∈ F ∧ picked F 0 g ∧ picked F 3 g

theorem importStripe (p : Valid F) (h : dualPick F g) (s : Triple.Pair i j) :
    val g ∉ stage F ∧
    (∃ a ∈ arrivals F i, Portals.signal F a &&& stripe j ≠ 0) ∧
    ∀ t X, Bridge.Uniform F i t X → t = j ∧ val g &&& stripe j = X := by
  have a : i = 0 ∨ i = 3 := s.imp And.left And.left
  have b : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have pi : picked F i g := by rcases a with rfl|rfl;exact h.2.1;exact h.2.2
  have pj : picked F j g := by rcases b with rfl|rfl;exact h.2.1;exact h.2.2
  obtain ⟨_,u,k,d,l,y⟩ := pickedFacts a pi
  have r := (pickedFacts b pj).2.1
  have sp : i ∈ positions := by rcases a with rfl|rfl <;> decide
  have st : j ∈ positions := by rcases b with rfl|rfl <;> decide
  have disj : stripe i &&& stripe j = 0 := by rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have n : val g ∉ stage F := by
    intro m;have := Six.localPure p m i sp u;exact r (by bv_decide)
  have e : block k = i := beq_iff_eq.mp l
  have off : Lens.window k &&& stripe j = 0 := by
    have tab : ∀ k ∈ positions, block k = i → Lens.window k &&& stripe j = 0 := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    exact tab k d e
  have mem : val g ∈ wires F := tailVal (List.mem_map_of_mem h.1)
  have used : usedAt F k (val g) := decide_eq_true (.inl y)
  have v : Flow.rest k (val g) &&& stripe j = val g &&& stripe j := by unfold Flow.rest seeAt;bv_decide
  refine ⟨n,?_,?_⟩
  · apply Classical.byContradiction;intro no
    have z : ∀ q ∈ arrivals F i, Portals.signal F q &&& stripe j = 0 := by
      intro q m;exact Classical.byContradiction fun o => no ⟨q,m,o⟩
    have m := Portals.span p (r:=i) (D:=fun x => x &&& stripe j = 0)
      ⟨by bv_decide,by intro x y a b;bv_decide⟩ z _ d e _ mem used n
    exact r (v.symm.trans m)
  intro t X w
  have c := Bridge.uniformGap p w mem n d e used (by unfold seeAt;bv_decide)
  rw [c] at v
  have ty : t = j := by
    apply Classical.byContradiction;intro ne
    have z : stripe t &&& stripe j = 0 :=
      (show ∀ t ∈ positions, ∀ j ∈ positions, t ≠ j → stripe t &&& stripe j = 0 by native_decide)
        _ w.pos _ st ne
    have l := w.lane
    unfold localTo at l
    exact r (by bv_decide)
  subst t
  exact ⟨rfl,v.symm.trans w.lane⟩

theorem mutual95 (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95) :
    ∃ g, dualPick F g ∧ val g ∉ stage F ∧
      (∃ a ∈ arrivals F 0, Portals.signal F a &&& stripe 3 ≠ 0) ∧
      (∃ a ∈ arrivals F 3, Portals.signal F a &&& stripe 0 ≠ 0) ∧
      (∀ t X, Bridge.Uniform F 0 t X → t = 3 ∧ val g &&& stripe 3 = X) ∧
      (∀ t X, Bridge.Uniform F 3 t X → t = 0 ∧ val g &&& stripe 0 = X) := by
  obtain ⟨g,h⟩ := mutualBoth p.valid (globalNine p l q)
  obtain ⟨n,a,u⟩ := importStripe p.valid (g:=g) h (.inl ⟨rfl,rfl⟩)
  obtain ⟨_,b,v⟩ := importStripe p.valid (g:=g) h (.inr ⟨rfl,rfl⟩)
  exact ⟨g,h,n,a,b,u,v⟩

#print axioms mutual95
end
end MC.Cut.Strip.Fold.Triad.TwoGap
