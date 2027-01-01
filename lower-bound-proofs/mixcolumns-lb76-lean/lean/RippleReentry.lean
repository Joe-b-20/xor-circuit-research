import RippleReserve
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

theorem pairedOnly (p : Valid F) (f : affected F = [r]) (l : F.length ≤ 77) :
    r = 0 ∨ r = 3 := by
  have h := (firstArrival p f).1
  have k : r ∉ singles := fun s => by have := solo78 p s f;omega
  simp [blocks] at h;simp [singles] at k;omega

theorem basicRest (h : Basic F a) : signal F a = rest a.1 (val a.2) := by
  rw [val,restXor];simp only [Portals.signal,Flow.incoming,rawIn,h.1,h.2,↓reduceIte]

theorem mixedReturn (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F)
    (s : i ∈ positions) (y : block i = r) (u : receives F a i) :
    (i,a.2) ∈ arrivals F r ∧ (i,a.2) ≠ a := by
  obtain ⟨t,b,h⟩ := inside p m n s y u
  obtain ⟨w,g,_,_⟩ := arrival.mp m
  have k : val a.2 ∉ stage F := nonstage g
  have v := (importedValue p m n).1
  rw [v] at h
  have ht : seeAt i (val a.2) ≠ 0 := v ▸ u.2
  have l : i ∈ usesAt F a.2 := by
    have r0 := charged s u.1 k
    unfold place at r0
    split at r0
    next z =>
      have b1 := boxOut t z.2 k
      have y1 : i=1 ∨ i=4 := by simpa [dropHigh] using t
      rw [←(freeAt y1).2.1] at b1
      have e := (sameView t b1).1
      rw [b,(importedValue p m n).2.2.2.1] at e
      exact (ht e).elim
    exact r0
  refine ⟨arrival.mpr ⟨w,l,y,?_⟩,fun e => (importedValue p m n).2.2.2.2 (by
    have a1 : i = a.1 := congrArg Prod.fst e;rwa [←a1])⟩
  change signal F (i,a.2) ≠ 0
  rw [basicRest (show Basic F (i,a.2) from basicOf (a:=a) p m n)]
  change rest i (val a.2) ≠ 0
  intro e;apply k;rw [show val a.2 = seeAt i (val a.2) by unfold Flow.rest at e;bv_decide];exact h

def bandAt (r k i : Nat) := block i == k && i != r

theorem bandPair : ∀ r ∈ [0,3], ∀ j ∈ blocks, ∀ k ∈ blocks,
    sum2 (bandAt r j) (bandAt r k) ≤ 12 := by native_decide

theorem basicBand (p : Valid F) (f : affected F = [r]) (m : a ∈ arrivals F r)
    (b : Basic F a) (t : ∀ z ∈ arrivals F r, z.2 = a.2 → z = a) (k : r = 0 ∨ r = 3) :
    ∃ j ∈ blocks, ∀ i ∈ positions, receives F a i → bandAt r j i := by
  have diff (i) (s : i ∈ positions) (u : receives F a i) : i ≠ r := by
    intro z;subst i
    have v := (arrival.mp m).2.2.1
    have l := (List.mem_filter.mp (arrival.mp m).2.1).1
    have h : seeAt r (signal F a) = 0 := by
      have y := Harbor.hidden p m
      have b : Lens.window r &&& Lens.window a.1 = Lens.window r := by
        have q : ∀ j ∈ positions, Lens.window (block j) &&& Lens.window j =
            Lens.window (block j) := by native_decide
        rw [←v];exact q _ l
      unfold seeAt at y ⊢;bv_decide
    exact u.2 h
  by_cases l : ∃ j, Hit F r a j
  · obtain ⟨j,v⟩ := l
    refine ⟨_,blockMem v.1,?_⟩
    intro i s u
    have d : block i ≠ r := by
      by_cases h : signal F a ∈ stage F
      · exact basicViews p m b h s u f v
      intro e;obtain ⟨l,z⟩ := mixedReturn p m h s e u;exact z (t _ l rfl)
    exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (hitSame p f m ⟨s,d,u.1⟩ v),
      bne_iff_ne.mpr (diff i s u)⟩
  refine ⟨r,by rcases k with rfl|rfl <;> decide,?_⟩
  intro i s u
  exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (Classical.byContradiction
    fun t => l ⟨_,s,t,u.1⟩),bne_iff_ne.mpr (diff i s u)⟩

end
end MC.Cut.Strip.Ripple
