import RippleBank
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

def Bare (F : List Gate) (a d z o : Spot) :=
  ([signal F a, signal F d, signal F z, signal F o]).Nodup ∧
  missing F (signal F a) (signal F d) = 1 ∧ missing F (signal F a) (signal F z) = 1 ∧
  missing F (signal F d) (signal F z) = 1

theorem stripeEquality (p : Valid F) (f : affected F = [r]) (w : F.length ≤ 77)
    (s : t ∈ positions) (v : InStripe F r t) (c : arrivals F r = [a,d,z,o])
    (l : ∀ k ∈ arrivals F r, signal F k ∈ stage F)
    (h : signal F a ^^^ signal F d ^^^ signal F z ^^^ signal F o = 0) :
    r = 0 ∧ t = 2 ∧ F.length = 77 ∧ Bare F a d z o ∧
      ∀ ρ, Edit F ρ → changed ρ = 12 ∧ savings F ρ = 4 := by
  have y := pairedOnly p f w
  have m : a ∈ arrivals F r := by simp [c]
  have u := (List.mem_filter.mp (arrival.mp m).2.1).1
  have n : ¬Portals.view a.1 t := by
    intro q;have k := Harbor.hidden p m
    rw [viewLaw u s (v _ m),if_pos q] at k;exact (arrival.mp m).2.2.2 k
  have tab : ∀ i ∈ positions, (block i = 0 ∨ block i = 3) → ∀ t ∈ positions,
      ¬Portals.view i t → totalStripe t ≤ 12 ∧ (12 ≤ totalStripe t → block i = 0 ∧ t = 2) :=
    by native_decide
  have q := tab _ u (by rwa [(arrival.mp m).2.2.1]) _ s n
  rw [(arrival.mp m).2.2.1] at q
  have cost (X Y) : missing F X Y ≤ 1 := by unfold missing;split <;> decide
  have t1 := cost (signal F a) (signal F d);have t2 := cost (signal F a) (signal F z)
  have t3 := cost (signal F d) (signal F z)
  have price (ρ) (e : Edit F ρ) :
      changed ρ ≤ totalStripe t ∧ 4 ≤ savings F ρ ∧
      88 + savings F ρ ≤ F.length + changed ρ +
        missing F (signal F a) (signal F d) + missing F (signal F a) (signal F z) +
        missing F (signal F d) (signal F z) := by
    have k := stripeSavings p e s v;rw [c] at k
    exact ⟨stripeDamage p f e s v,k,stripeFour p f e s v c l h⟩
  obtain ⟨ρ,e⟩ := editExists p
  have b := price ρ e
  have j := q.2 (by omega)
  have x1 : missing F (signal F a) (signal F d) = 1 := by omega
  have x2 : missing F (signal F a) (signal F z) = 1 := by omega
  have x3 : missing F (signal F d) (signal F z) = 1 := by omega
  refine ⟨j.1,j.2,by omega,⟨?_,x1,x2,x3⟩,fun ρ e => by have := price ρ e;omega⟩
  have neq {X Y} (k : missing F X Y = 1) : X ≠ Y := by
    intro l;subst Y;simp [missing] at k
  have h1 := neq x1;have h2 := neq x2;have h3 := neq x3
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
  bv_decide

def Paired (X Y Z U : Mask) :=
  (X = Y ∧ Z = U) ∨ (X = Z ∧ Y = U) ∨ (X = U ∧ Y = Z)

theorem dichotomy (p : Valid F) (c : arrivals F r = [a,d,z,o])
    (l : ∀ k ∈ arrivals F r, signal F k ∈ stage F)
    (h : signal F a ^^^ signal F d ^^^ signal F z ^^^ signal F o = 0) :
    (∃ t ∈ positions, InStripe F r t) ∨
      Paired (signal F a) (signal F d) (signal F z) (signal F o) := by
  have m : a ∈ arrivals F r := by simp [c]
  have n (x) (u : x ∈ arrivals F r) : signal F x ≠ 0 := (arrival.mp u).2.2.2
  obtain ⟨t,s,w⟩ := laneStage p (l _ m) (n _ m)
  have part (x) (u : x ∈ arrivals F r) :
      (signal F x &&& stripe t) = 0 ∨ (signal F x &&& stripe t) = signal F x := by
    obtain ⟨j,y,v⟩ := laneStage p (l _ u) (n _ u)
    by_cases e : j=t
    · exact .inr (e ▸ v)
    have := stripeApart y s e;unfold localTo at v;left;bv_decide
  by_cases v : InStripe F r t
  · exact .inl ⟨_,s,v⟩
  right
  have na := n _ m
  have nd := n d (by simp [c]);have nz := n z (by simp [c]);have no := n o (by simp [c])
  have xd := part d (by simp [c]);have xz := part z (by simp [c]);have xo := part o (by simp [c])
  simp [InStripe,c] at v
  unfold localTo at w v;unfold Paired;bv_decide

end
end MC.Cut.Strip.Ripple
