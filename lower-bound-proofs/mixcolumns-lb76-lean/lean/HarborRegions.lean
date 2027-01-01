import HarborTwo
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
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

theorem clean (f : affected F = [r]) (s : i ∈ positions) (l : block i ≠ r) :
    ¬crosses F (block i) := by
  intro e
  have a : block i ∈ affected F := List.mem_filter.mpr ⟨blockMem s,decide_eq_true e⟩
  rw [f] at a;exact l (List.mem_singleton.mp a)

theorem cleanSame (p : Valid F) (f : affected F = [r]) (m : x ∈ wires F)
    (n : x ∉ stage F) (s : i ∈ positions) (a : block i ≠ r) (u : usedAt F i x)
    (t : j ∈ positions) (b : block j ≠ r) (v : usedAt F j x) : block i = block j := by
  rcases Nat.lt_trichotomy i j with l|rfl|l
  · have k := ((commonClean p s t l (clean f s a) (clean f t b) m u v).resolve_left n).1
    rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  · rfl
  have k := ((commonClean p t s l (clean f t b) (clean f s a) m v u).resolve_left n).1
  rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

def Hit (F : List Gate) (r : Nat) (a : Spot) (j : Nat) :=
  j ∈ positions ∧ block j ≠ r ∧ usedAt F j (val a.2)

def Cluster (F : List Gate) (r k : Nat) :=
  ∀ a ∈ arrivals F r, ∀ j, Hit F r a j → block j = k

theorem hitSame (p : Valid F) (f : affected F = [r]) (m : a ∈ arrivals F r)
    (u : Hit F r a i) (v : Hit F r a j) : block i = block j :=
  cleanSame p f (tailVal (List.mem_map_of_mem (arrival.mp m).1))
    (nonstage (arrival.mp m).2.1) u.1 u.2.1 u.2.2 v.1 v.2.1 v.2.2

theorem hidden (_p : Valid F) (_m : a ∈ arrivals F r) :
    seeAt a.1 (signal F a) = 0 := by
  have h (x) : seeAt a.1 (rawIn F a.1 x) = 0 := by
    unfold rawIn;split <;> simp only [Flow.rest,seeAt] <;> bv_decide
  have x := h a.2.1;have z := h a.2.2
  unfold Portals.signal Flow.incoming;unfold seeAt at x z ⊢;bv_decide

theorem atLane (p : Valid F) (a1 : a ∈ arrivals F r) (t : signal F a ∈ stage F) :
    ∃ s ∈ positions, ¬Portals.view a.1 s ∧ ∀ i ∈ positions, receives F a i → Portals.view i s := by
  have n : signal F a ≠ 0 := (arrival.mp a1).2.2.2
  obtain ⟨s,b,c⟩ := laneStage p t n
  refine ⟨s,b,?_,?_⟩
  · intro h
    have y := hidden p a1
    rw [viewLaw (List.mem_filter.mp (arrival.mp a1).2.1).1 b c,if_pos h] at y
    exact n y
  intro i m u;apply Classical.byContradiction;intro v
  exact u.2 (by rw [viewLaw m b c,if_neg v])

def possible (r k t i : Nat) := (block i == r || block i == k) && Portals.view i t

theorem clusterTable :
    ∀ i ∈ positions, ∀ j ∈ positions, block i = block j →
    ∀ k ∈ blocks, ∀ s ∈ positions, ¬Portals.view i s → ∀ t ∈ positions, ¬Portals.view j t →
    sum2 (possible (block i) k s) (possible (block i) k t) ≤ 12 := by native_decide

theorem clustered {k₁ : Nat} (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,b'])
    (x : signal F a ∈ stage F) (y : signal F b' ∈ stage F)
    (ne : a.2 ≠ b'.2) (u : k₁ ∈ blocks) (c : Cluster F r k₁) : 78 ≤ F.length := by
  have m : a ∈ arrivals F r := by simp [e]
  have n : b' ∈ arrivals F r := by simp [e]
  obtain ⟨s,v,h,l⟩ := atLane p m x
  obtain ⟨t,w,b,d⟩ := atLane p n y
  have z (k) (m : k ∈ arrivals F r) (s)
      (h : ∀ i ∈ positions, receives F k i → Portals.view i s) :
      ∀ i ∈ positions, receives F k i → possible r k₁ s i := by
    intro i a b
    refine Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr ?_,h i a b⟩
    by_cases y : block i = r
    · exact .inl (beq_iff_eq.mpr y)
    exact .inr (beq_iff_eq.mpr (c k m i ⟨a,y,b.1⟩))
  have j := twoPrice p f e x y _ _ (z _ m _ l) (z _ n _ d) ne
  obtain ⟨_,o,q,_⟩ := arrival.mp m
  obtain ⟨_,o',q',_⟩ := arrival.mp n
  have g := clusterTable _ (List.mem_filter.mp o).1 _ (List.mem_filter.mp o').1
    (q.trans q'.symm) _ u _ v h _ w b
  rw [q] at g;omega

end
end MC.Cut.Strip.Harbor
