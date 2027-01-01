import RippleStripe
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

variable {X Y Z U : Mask}

theorem threeClosed (x y z : Mask) : Space (threeSpace x y z) := by
  refine ⟨.inl (.inl rfl),?_⟩
  intro l m a b;unfold threeSpace plane at *;bv_decide

def missing (F : List Gate) (x y : Mask) : Nat :=
  if x ^^^ y ∈ 0::stage F then 0 else 1

theorem installPair (b : Build F P) (h : x ∈ top P) (l : y ∈ top P)
    (t : singleLane (x ^^^ y)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ x ^^^ y ∈ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + missing F x y := by
  rw [missing];split
  next a =>
    exact ⟨P,b,stays _,List.mem_cons.mpr ((List.mem_cons.mp a).imp_right
      fun v => b.cover v),by omega⟩
  exact b.extendBase h l t

theorem coverSpace (b : Build F P) (s : t ∈ positions)
    (a : X ∈ stage F) (d : Y ∈ stage F) (z : Z ∈ stage F)
    (l : localTo t X) (u : localTo t Y) (v : localTo t Z)
    (h : X ^^^ Y ^^^ Z ∈ stage F) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P +
      missing F X Y + missing F X Z + missing F Y Z ∧
      ∀ x, threeSpace X Y Z x → x ∈ top Q := by
  have here' {P} (b : Build F P) {x} (m : x ∈ stage F) : x ∈ top P :=
    List.mem_cons_of_mem _ (b.cover m)
  unfold localTo at l u v
  obtain ⟨M,c,r,x,k⟩ := installPair b (here' b a) (here' b d) (laneOf s (by bv_decide))
  obtain ⟨N,w,g,y,j⟩ := installPair c (here' c a) (here' c z) (laneOf s (by bv_decide))
  obtain ⟨Q,e,o,m,i⟩ := installPair w (here' w d) (here' w z) (laneOf s (by bv_decide))
  refine ⟨Q,e,⟨r.base.trans (g.base.trans o.base),fun l =>
    (r.store l).trans ((g.store l).trans (o.store l))⟩,by omega,?_⟩
  intro T p
  have q : T=0 ∨ T=X ∨ T=Y ∨ T=Z ∨ T=X ^^^ Y ∨ T=X ^^^ Z ∨ T=Y ^^^ Z ∨ T=X ^^^ Y ^^^ Z := by
    unfold threeSpace plane at p;bv_decide
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self
  · exact here' e a
  · exact here' e d
  · exact here' e z
  · exact o.base (g.base x)
  · exact o.base y
  · exact m
  exact here' e h

theorem stripeFour (p : Valid F) (f : affected F = [r]) (e : Edit F ρ)
    (s : t ∈ positions) (v : InStripe F r t) (c : arrivals F r = [a,d,z,o])
    (l : ∀ k ∈ arrivals F r, signal F k ∈ stage F)
    (h : signal F a ^^^ signal F d ^^^ signal F z ^^^ signal F o = 0) :
    88 + savings F ρ ≤ F.length + changed ρ +
      missing F (signal F a) (signal F d) + missing F (signal F a) (signal F z) +
      missing F (signal F d) (signal F z) := by
  have ma : a ∈ arrivals F r := by simp [c]
  have md : d ∈ arrivals F r := by simp [c]
  have mz : z ∈ arrivals F r := by simp [c]
  have mo : o ∈ arrivals F r := by simp [c]
  have q : signal F a ^^^ signal F d ^^^ signal F z = signal F o := by bv_decide
  obtain ⟨P,b,w,u⟩ := e.allocation p
  obtain ⟨Q,k,g,b1,j⟩ := coverSpace b s (l _ ma) (l _ md) (l _ mz)
    (v _ ma) (v _ md) (v _ mz) (by rw [q];exact l _ mo)
  have fix (i) (y : i ∈ positions) : Makes (Bundle.stock Q i) i (damages ρ i) := by
    have supply := (b.stock w i y).trans (g.store i)
    have out (x) (m : x ∈ primary (col i)) := supply (haveOutput p ρ y m)
    have keys (x) (m : x ∈ wrong ρ i) : Harbor.diff ρ x ∈ Bundle.stock Q i := by
      apply Harbor.here;apply j
      apply e.outputSpan p y (threeClosed _ _ _) _ (List.mem_filter.mp m).1
      intro u m n _
      by_cases h : leak F u = 0
      · exact .inl (.inl (by simp [seeAt,h]))
      obtain ⟨i1,r1,k1⟩ := erasedAt p f m n h
      rw [←k1,viewLaw y s (v _ r1)]
      split
      · simp only [c,List.mem_cons,List.not_mem_nil,or_false] at r1
        generalize (i1,u) = t0 at r1 ⊢
        rcases r1 with rfl|rfl|rfl|rfl <;> unfold threeSpace plane <;> bv_decide
      exact .inl (.inl rfl)
    simpa using byKeys (G:=[]) out True.intro keys
  have := k.finishOn (S:=Bundle.stock Q) (B:=damages ρ) (fun _ _ => List.Subset.refl _) fix
  unfold changed;omega

end
end MC.Cut.Strip.Ripple
