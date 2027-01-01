import EchoEdge
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def Scenario (F H : List Gate) (T : Mask) (r : Nat) :=
  Exact F T r ∧ Prepared F T H ∧
  (∀ t, T.getLsbD t → repeats F ≤ capacityAt r t ∧
    (8 < repeats F → ∃ j, TwoRegions F H T r t j)) ∧
  (∃ j ∈ positions, seeAt j T = T ∧ ∃ h g, Separated F H j h g) ∧
  ∀ j ∈ positions, seeAt j T = T → System F H j T ∧
    ∀ x y z a b c, Solo j → Triple F H j x y z a b c → Restriction F H j a b c

def Frontier (F : List Gate) :=
  (routedCost F = 90 ∧ 78 ≤ F.length ∧ 3 ≤ repeats F ∧ repeats F ≤ 12 ∧
     (F.length = 87 ↔ repeats F = 3) ∧
    (Routes.shared F).length = repeats F ∧ Trail.Boundary F ∧
    ∃ T r H, Scenario F H T r)
  ∨ (91 ≤ routedCost F ∧ 4 ≤ repeats F)

theorem alternatives (p : Minimum F) (v : F.length ≤ 87) : Frontier F := by
  have a := noBlanks p
  have z := Routes.balance F
  have ok : Valid F := ⟨p.1,freshLeast (asRun p.1) (leastBoth p)⟩
  have y := Lens.transfer ok v
  by_cases t : routedCost F ≤ 90
  · have c := paths ok t (by omega)
    obtain ⟨T,r,_,_,_,_,d,q,_,_,k,u,_⟩ := c.2.2
    obtain ⟨L,y',a',b'⟩ := realUses q k
    have many := manyHidden q
    have n : Trail.Boundary F := ⟨c,atMostOne q,by omega,T,r,d,q,k,u,L,y',by omega,b'⟩
    obtain ⟨H,w⟩ := prepare ok T
    have low := floor78 ok t
    refine .inl ⟨by omega,low,by omega,by omega,by omega,q.number,n,T,r,H,q,w,
      fun _ z => ⟨repeatBound q z,topCase q w z⟩,
      Echo.paired n.1 (by omega) q w,?_⟩
    exact fun j s h => ⟨system q w s h,fun _ _ _ _ _ _ k u => starLaw q w s h k u⟩
  exact .inr ⟨by omega,by omega⟩

/-- The mask and cost tests below do not quantify over shorter programs. -/
structure Candidate (F : List Gate) : Prop where
  old : Trail.Remaining F
  noneMissing : Routes.absent F = 0
  needed : ∀ g ∈ F, neededSomewhere F (val g)
  schedule : Stable F ∧ Robust F
  schedules : ∀ K, Computes K → (K.map val).Perm (F.map val) → (Stable K ∧ Robust K) ∧ Routes.absent K = 0
  frontier : Frontier F
  small : F.length ≤ 77 → 91 ≤ routedCost F ∧ 14 ≤ repeats F

theorem forMinimum (p : Minimum F) (v : F.length ≤ 87) : Candidate F := by
  obtain ⟨K,s,_,b⟩ := Trail.reduction p.1 v
  have z := p.2 K b.1.old.old.valid.ok
  have eq := s.eq_of_length (Nat.le_antisymm s.length_le z)
  subst K
  refine ⟨b,noBlanks p,fun _ => neededAll p,⟨stable p,robust p⟩,?_,alternatives p v,?_⟩
  · intro H o e
    have l : H.length = F.length := by simpa using e.length_eq
    have a : Minimum H := ⟨o,fun G c => by rw [l];exact p.2 _ c⟩
    exact ⟨⟨stable a,robust a⟩,noBlanks a⟩
  intro l
  have := smallNeeds91 b.1.old.old.valid l
  omega

theorem reduction (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Candidate F := by
  obtain ⟨F,p,n⟩ := chooseShortest h
  exact ⟨F,n,forMinimum p (by omega)⟩

theorem optimalIff : MC.Optimal88 ↔ ¬∃ F, Candidate F := by
  constructor
  · rintro h ⟨F,a⟩
    exact Trail.optimalIff.mp h ⟨F,a.old⟩
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,a⟩ := reduction h (by omega)
  exact n ⟨F,a⟩

#print axioms starLaw
#print axioms physicalEdit
#print axioms independent
#print axioms reduction
#print axioms optimalIff

end
end MC.Cut.Strip.Echo
