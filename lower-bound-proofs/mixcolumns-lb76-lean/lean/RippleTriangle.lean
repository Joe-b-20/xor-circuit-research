import RippleTriple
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

def Triangle (F : List Gate) (r : Nat) :=
  (∃ a d z, (∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d ∨ k = z) ∧
      signal F a ∉ stage F ∧ signal F d ∈ stage F ∧ signal F z ∈ stage F ∧
      signal F a = signal F d ^^^ signal F z ∧ ¬singleLane (signal F a)) ∧
  (∀ ρ, Edit F ρ → 3 ≤ savings F ρ ∧ 87 + savings F ρ ≤ F.length + changed ρ ∧
    90 ≤ F.length + changed ρ)

theorem triangleOf (p : Valid F) (f : affected F = [r])
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d ∨ k = z)
    (n : signal F a ∉ stage F) (l : signal F d ∈ stage F) (t : signal F z ∈ stage F)
    (q : signal F a = signal F d ^^^ signal F z) : Triangle F r := by
  have m := (c a).mpr (.inl rfl)
  have y := (c d).mpr (.inr (.inl rfl))
  have w := (c z).mpr (.inr (.inr rfl))
  have ns : ¬singleLane (signal F a) := by
    have b := basicOf p m n
    rw [(importedValue p m n).1]
    exact fun s => nonstage (arrival.mp m).2.1 (keepAll (arrival.mp m).1 b.1 b.2 s p.ok.1 p.fr)
  refine ⟨⟨a,d,z,c,n,l,t,q,ns⟩,?_⟩
  intro ρ e
  have sv := threeSaved p e m n y w l t q
  have pr := planePrice p e f l t (by rwa [←q]) (by
    intro k v;rcases (c _).mp v with rfl|rfl|rfl <;> simp [plane,q])
  exact ⟨sv,by omega,by omega⟩

theorem triangle92 (p : Valid F) (f : affected F = [r]) (v : routedCost F ≤ 92)
    (e : arrivals F r = [a,d,z]) (o : Isolates F r ∨ ∃ k ∈ arrivals F r, signal F k ∉ stage F) :
    Triangle F r := by
  obtain ⟨u,_,h⟩ := tight3 p v (firstArrival p f).1 (by simp [e])
  obtain ⟨k,b,n⟩ := o.resolve_left u
  have uniq := (h k b n).1
  have st (x) (m : x ∈ arrivals F r) (l : k ≠ x) : signal F x ∈ stage F :=
    Classical.byContradiction fun y => l (uniq x m y)
  have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
  simp [e] at nd
  have ma : a ∈ arrivals F r := by simp [e]
  have md : d ∈ arrivals F r := by simp [e]
  have mz : z ∈ arrivals F r := by simp [e]
  have q : signal F a ^^^ signal F d ^^^ signal F z = 0 := by
    rcases tripleLaw p u e with ⟨l,t⟩|c
    · have other (x) (m : x ∈ arrivals F r) : signal F x = signal F a := by
        simp [e] at m;rcases m with rfl|rfl|rfl <;> simp_all only
      have nk := other _ b
      exact (nd.1.1 ((uniq _ ma (nk ▸ n)).symm.trans (uniq _ md (by rwa [←l,←nk])))).elim
    exact c
  simp [e] at b
  rcases b with rfl|rfl|rfl
  · exact triangleOf p f (by simp [e]) n (st _ md nd.1.1) (st _ mz nd.1.2) (by bv_decide)
  · exact triangleOf p f (by simp [e,or_comm,or_left_comm]) n
      (st _ ma (Ne.symm nd.1.1)) (st _ mz nd.2) (by bv_decide)
  exact triangleOf p f (by simp [e,or_comm,or_left_comm]) n
    (st _ ma (Ne.symm nd.1.2)) (st _ md (Ne.symm nd.2)) (by bv_decide)

end
end MC.Cut.Strip.Ripple
