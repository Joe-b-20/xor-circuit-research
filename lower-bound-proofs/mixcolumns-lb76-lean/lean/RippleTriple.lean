import RippleDamage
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

/-- A stage-valued arrival cannot consume the mixed root if
the two labels add to a value already in the stage. -/
theorem noStep (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F)
    (y : d ∈ arrivals F r) (l : signal F d ∈ stage F)
    (h : signal F a ^^^ signal F d ∈ stage F) : ¬Child a.2 d.2 := by
  intro u
  have x : rawIn F d.1 (val a.2) = 0 := if_neg (nonstage (arrival.mp m).2.1)
  have nz : signal F d ≠ 0 := (arrival.mp y).2.2.2
  have eq : val d.2 = signal F a ^^^ signal F d := by
    rw [(importedValue p m n).1]
    unfold Portals.signal Flow.incoming at nz ⊢
    unfold val
    rcases u with b|b <;> rw [b] at x <;> unfold val at b <;>
      rcases singleRaw p y l with ⟨z,t⟩|⟨z,t⟩ <;> bv_decide
  exact nonstage (arrival.mp y).2.1 (eq.symm ▸ h)

theorem threeSaved (p : Valid F) (e : Edit F ρ) (m : a ∈ arrivals F r)
    (n : signal F a ∉ stage F) (y : d ∈ arrivals F r) (w : z ∈ arrivals F r)
    (l : signal F d ∈ stage F) (t : signal F z ∈ stage F)
    (q : signal F a = signal F d ^^^ signal F z) : 3 ≤ savings F ρ := by
  have nz : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have ne := Harbor.distinct p y w l t (by bv_decide)
  obtain ⟨o,h⟩ := (ordinaryStrict p r).consumer (mixedRoot p m n).1
  have od : o.2 ≠ d.2 := by
    intro k;have b := h.2.1;rw [k] at b
    exact noStep p m n y l (by rw [show signal F a ^^^ signal F d = signal F z by bv_decide];exact t) b
  have oz : o.2 ≠ z.2 := by
    intro k;have b := h.2.1;rw [k] at b
    exact noStep p m n w t (by rw [show signal F a ^^^ signal F z = signal F d by bv_decide];exact l) b
  have o0 : o.2 ∈ F.filter (removed F ρ) :=
    List.mem_filter.mpr ⟨h.1.1,freeChild (vanish p e m n) h⟩
  have d0 : d.2 ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨(arrival.mp y).1,e.saves p y⟩
  have z0 : z.2 ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨(arrival.mp w).1,e.saves p w⟩
  exact subLen (show [o.2,d.2,z.2].Nodup by simp [od,oz,ne])
    (ys:=F.filter (removed F ρ)) (List.cons_subset.mpr ⟨o0,List.cons_subset.mpr ⟨d0,List.cons_subset.mpr ⟨z0,by simp⟩⟩⟩)

end
end MC.Cut.Strip.Ripple
