import PortalsFloor
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}

def Escape (F : List Gate) :=
  92 ≤ routedCost F ∧ 15 + Routes.absent F ≤ repeats F ∧
  (F.length = 76 → 16 + Routes.absent F ≤ repeats F) ∧
  (∀ r s t D, ¬Profile F r s t D) ∧
  (∀ r, affected F = [r] → ∃ a ∈ arrivals F r, ∃ b ∈ arrivals F r,
    signal F a ≠ signal F b ∧
    (signal F a ∉ stage F ∨ signal F b ∉ stage F ∨ signal F a ^^^ signal F b ∉ stage F ∨
     ∃ d ∈ arrivals F r, ¬plane (signal F a) (signal F b) (signal F d)))

theorem escape (p : Valid F) (h : F.length ≤ 77) : Escape F := by
  obtain ⟨u,v,n⟩ := smallNeeds92 p h
  have k : ∀ r s t D, ¬Profile F r s t D := fun _ _ _ _ q => by have := q.floor.1;omega
  refine ⟨u,v,n,k,?_⟩
  intro r e
  have d : ∃ a ∈ arrivals F r, ∃ b ∈ arrivals F r, signal F a ≠ signal F b := by
    apply Classical.byContradiction;intro t
    obtain ⟨s,j,D,q⟩ := common p e (fun a x b y => Classical.byContradiction
      (fun f => t ⟨a,x,b,y,f⟩))
    exact k _ _ _ _ q
  obtain ⟨a,x,b,y,z⟩ := d
  refine ⟨a,x,b,y,z,?_⟩
  apply Classical.byContradiction;intro l
  have m := planeCase p e (x:=signal F a) (y:=signal F b)
    (Classical.byContradiction fun t => l (.inl t))
    (Classical.byContradiction fun t => l (.inr (.inl t)))
    (Classical.byContradiction fun t => l (.inr (.inr (.inl t))))
    (arrival.mp x).2.2.2 (arrival.mp y).2.2.2 z
    (fun d y => Classical.byContradiction fun o => l (.inr (.inr (.inr ⟨d,y,o⟩))))
  omega

def LowCase (F : List Gate) :=
  78 ≤ F.length ∧ repeats F ≤ 13 ∧ (Routes.shared F).length = repeats F ∧
  (∀ g ∈ F, (usesAt F g).length ≤ 2) ∧
  ∃ r s t D, Profile F r s t D ∧
    88 + (arrivals F r).length ≤ F.length + total F r s t ∧
    (arrivals F r).length ≤ 3 ∧ (s ≠ t → (arrivals F r).length = 1) ∧
    (F.length = 78 → (arrivals F r).length = 2 ∧ s = t ∧ total F r s t = 12 ∧
      ((r = 0 ∧ s = 2) ∨ (r = 2 ∧ s = 7))) ∧
    (∀ a b, arrivals F r = [a,b] → signal F a = signal F b) ∧
    (∀ a b d, arrivals F r = [a,b,d] →
       (signal F a = signal F b ∧ signal F a = signal F d) ∨
       (signal F a ^^^ signal F b ^^^ signal F d = 0 ∧ ¬Forked F r))

structure Candidate (F : List Gate) : Prop where
  old : Echo.Candidate F
  global : 88 + (blocks.map (due F)).sum ≤ routedCost F
  overload : ∃ r ∈ affected F, Shortage F r ∧ due F r < frequency F r
  low : routedCost F ≤ 91 → LowCase F
  small : F.length ≤ 77 → Escape F
  cases : (routedCost F ≤ 91 ∧ 78 ≤ F.length ∧ repeats F ≤ 13) ∨
          (92 ≤ routedCost F ∧ 5 ≤ repeats F)

theorem refineCandidate (c : Echo.Candidate F) : Candidate F := by
  have p := c.old.1.old.old.valid
  have h := c.old.1.old.old.high
  have := Routes.balance F
  have := c.noneMissing
  have := Lens.transfer p h
  refine ⟨c,globalPrice p,?_,?_,escape p,?_⟩
  · obtain ⟨r,u,y,_⟩ := deficit p h
    exact ⟨r,u,y,Nat.lt_of_not_ge fun z => y (shrink (stronger p r) z)⟩
  · intro l
    obtain ⟨r,s,t,D,q,w,u,b,y,k⟩ := by91 p l (by omega)
    have f := q.floor
    exact ⟨f.1,by omega,b,y,r,s,t,D,q,q.physical,u,w,f.2.2.2,k⟩
  by_cases z : routedCost F ≤ 91
  · have k := floor78 p z
    exact .inl ⟨z,k,by omega⟩
  exact .inr ⟨by omega,by omega⟩

theorem reduction (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Candidate F := by
  obtain ⟨F,n,c⟩ := Echo.reduction h v
  exact ⟨F,n,refineCandidate c⟩

theorem optimalIff : MC.Optimal88 ↔ ¬∃ F, Candidate F := by
  rw [Echo.optimalIff]
  exact ⟨fun h ⟨_,y⟩ => h ⟨_,y.old⟩,fun h ⟨_,y⟩ => h ⟨_,refineCandidate y⟩⟩

#print axioms floor78
#print axioms Profile.physical
#print axioms escape
#print axioms reduction
#print axioms optimalIff

end
end MC.Cut.Strip.Portals
