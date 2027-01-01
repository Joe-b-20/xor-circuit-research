import RippleEquality
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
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
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

def Uniform77 (F : List Gate) (r : Nat) (a d z o : Spot) :=
  r = 0 ∧ InStripe F r 2 ∧ F.length = 77 ∧ Bare F a d z o ∧
  ∀ ρ, Edit F ρ → changed ρ = 12 ∧ savings F ρ = 4

def TwoPairs (F : List Gate) (r : Nat) (a d z o : Spot) :=
  Paired (signal F a) (signal F d) (signal F z) (signal F o) ∧
  (∃ x ∈ stage F, ∃ y ∈ stage F, ¬singleLane (x ^^^ y) ∧
     ∀ k ∈ arrivals F r, signal F k = x ∨ signal F k = y) ∧
  (∀ ρ, Edit F ρ → 2 ≤ savings F ρ ∧ 87 + savings F ρ ≤ F.length + changed ρ ∧
    89 ≤ F.length + changed ρ)

theorem crossPair (p : Valid F) (f : affected F = [r]) (w : F.length ≤ 77)
    (c : arrivals F r = [a,d,z,o]) (l : ∀ k ∈ arrivals F r, signal F k ∈ stage F)
    (v : ¬ ∃ t ∈ positions, InStripe F r t)
    (h : Paired (signal F a) (signal F d) (signal F z) (signal F o)) :
    TwoPairs F r a d z o := by
  obtain ⟨u,mu,b,mb,n,_⟩ := (escape p w).2.2.2.2 _ f
  have two (k) (m : k ∈ arrivals F r) : signal F k = signal F u ∨ signal F k = signal F b := by
    have one (x) (u : x ∈ arrivals F r) :
        oneOf (signal F a) (signal F d) (signal F z) (signal F o) (signal F x) := by
      simp [c] at u;rcases u with rfl|rfl|rfl|rfl <;> simp [oneOf]
    have l1 := one _ mu;have l2 := one _ mb;have l3 := one _ m
    unfold oneOf at l1 l2 l3;unfold Paired at h;bv_decide
  have zero : signal F u ^^^ signal F b ≠ 0 := by bv_decide
  have ns : ¬singleLane (signal F u ^^^ signal F b) := by
    intro s
    have nz := (arrival.mp mu).2.2.2
    have ny := (arrival.mp mb).2.2.2
    obtain ⟨i,t,x⟩ := laneStage p (l _ mu) nz
    obtain ⟨j,q,y⟩ := laneStage p (l _ mb) ny
    obtain ⟨k,g,r1⟩ := someLane zero
    have ij := sameLane t x nz q y ny g (singleOK s _ g r1) (by simp)
    subst j;apply v;refine ⟨_,t,?_⟩
    intro a m;rcases two _ m with e|e <;> rw [e] <;> assumption
  refine ⟨h,⟨_,l _ mu,_,l _ mb,ns,two⟩,?_⟩
  intro ρ e
  have ne := Harbor.distinct p mu mb (l _ mu) (l _ mb) n
  have y : 2 ≤ savings F ρ := e.paidOnce p [u,b] (by simp [ne]) (by
    intro k m;refine ⟨r,?_⟩;simp at m;rcases m with rfl|rfl <;> assumption)
  have k := planePrice p e f (l _ mu) (l _ mb) ns (by
    intro k m;unfold plane;rcases two k m with q|q <;> simp [q])
  exact ⟨y,by omega,by omega⟩

theorem four92 (p : Valid F) (v : routedCost F ≤ 92) (f : affected F = [r]) (w : F.length ≤ 77)
    (c : arrivals F r = [a,d,z,o]) :
    (∀ k ∈ arrivals F r, signal F k ∈ stage F) ∧
      signal F a ^^^ signal F d ^^^ signal F z ^^^ signal F o = 0 ∧
      (Uniform77 F r a d z o ∨ TwoPairs F r a d z o) := by
  obtain ⟨l,h⟩ := singleFour p v f w c
  refine ⟨l,h,?_⟩
  by_cases k : ∃ t ∈ positions, InStripe F r t
  · obtain ⟨t,s,k⟩ := k
    obtain ⟨b,rfl,y,z,u⟩ := stripeEquality p f w s k c l h
    exact .inl ⟨b,k,y,z,u⟩
  exact .inr (crossPair p f w c l k ((dichotomy p c l h).resolve_left k))

end
end MC.Cut.Strip.Ripple
