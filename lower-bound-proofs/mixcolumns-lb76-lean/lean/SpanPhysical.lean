import SpanRank
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
def OneStripe (F : List Gate) (t : Nat) :=
  ∀ r, Ripple.InStripe F r t

theorem singleBand (p : Valid F) (s : t ∈ positions) (q : OneStripe F t)
    (w : InPlane F X Y) : Only F t ∧ Flat F X Y := by
  have k (x) (m : Foreign F x) : localTo t x ∧ plane X Y x := by
    obtain ⟨n,r,a,h,b⟩ := m
    have L := q r _ h
    have A : signal F a ∈ stage F := by
      apply Classical.byContradiction;intro e
      obtain ⟨d,l,v,_⟩ := importedValue p h e
      rw [d] at L
      exact nonstage (arrival.mp h).2.1 (keepAll (arrival.mp h).1 l v (laneOf s L) p.ok.1 p.fr)
    have u := singleRaw p h A
    have y : signal F a = x := by
      unfold Portals.signal Flow.incoming
      rcases u with ⟨j,k⟩|⟨j,k⟩ <;> rcases b with d|d <;> bv_decide
    rw [←y];exact ⟨L,w _ _ h⟩
  exact ⟨fun _ h => (k _ h).1,fun _ h => (k _ h).2⟩

/-- The basis need not be available in the shared stage. Only the actual
imports must lie on one stripe and have dimension at most two. -/
theorem anyStripe (p : Valid F) (s : t ∈ positions) (q : OneStripe F t)
    (w : InPlane F X Y) : (if t = 7 then 77 else 80) ≤ F.length := by
  obtain ⟨h,f⟩ := singleBand p s q w
  split
  next u =>
    subst t;apply Nat.le_of_not_gt;intro l
    exact noThree f (rankThree p (by omega) q)
  next u =>
    apply Nat.le_of_not_gt;intro l
    obtain ⟨A,m,v⟩ := (rankOrSeven p (by omega)).resolve_left (noThree f)
    exact m.1 (apartZero s (by decide) u (h _ m) v)

theorem Cross.onlyTwo (p : Valid F) (h : Cross F X Y w) (m : Foreign F x) : x = X ∨ x = Y := by
  obtain ⟨a,b,_,u,v,n,d,f,_⟩ := h
  rcases f _ m with z|z|z|z
  · exact (m.1 z).elim
  · exact .inl z
  · exact .inr z
  obtain ⟨_,⟨i,s,l⟩,_⟩ := foreignInfo p m
  by_cases j : i = 7
  · subst i
    have H : localTo 7 Y := by
      have K := (Ripple.oneSpace 7).add l u
      rwa [show x ^^^ X = Y by bv_decide] at K
    exact (b.1 (apartZero v s n d H)).elim
  have r := stripeApart s (by decide : 7 ∈ positions) j
  have R := stripeApart v (by decide : 7 ∈ positions) n
  apply (a.1 _).elim;unfold localTo at d l u;bv_decide

def Readers (F : List Gate) (X Y : Mask) :=
  F.filter fun g => decide (val g ∉ stage F ∧ (readsMask g X ∨ readsMask g Y))

theorem Cross.readers (p : Valid F) (h : Cross F X Y w) :
    (Readers F X Y).length ≤ 4 ∧ ∀ r, ∀ a ∈ arrivals F r, a.2 ∈ Readers F X Y := by
  have k : Readers F X Y ⊆ F.filter (zeroGate F X Y) := by
    intro g m
    obtain ⟨d,t⟩ := List.mem_filter.mp m
    obtain ⟨n,e⟩ := of_decide_eq_true t
    refine List.mem_filter.mpr ⟨d,decide_eq_true ⟨n,?_⟩⟩
    rcases e with (y|y)|(y|y) <;> rw [y] <;> simp [plane]
  refine ⟨Nat.le_trans (subLen ((gatesND p.fr).filter _) k) h.2.2.2.2.2.2.2.2.2.2,?_⟩
  intro r a m
  have s := (List.mem_filter.mp (arrival.mp m).2.1).1
  refine List.mem_filter.mpr ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,?_⟩⟩
  by_cases i : rawIn F a.1 a.2.1 = 0
  · have d : rawIn F a.1 a.2.2 ≠ 0 := by
      intro z;apply (arrival.mp m).2.2.2;simp [Flow.incoming,i,z]
    have e := ((rawCases p s a.2.2).resolve_left d).2
    have o := h.onlyTwo p ⟨d,r,a,m,.inr rfl⟩
    rw [e] at o
    exact o.imp Or.inr Or.inr
  have e := ((rawCases p s a.2.1).resolve_left i).2
  have o := h.onlyTwo p ⟨i,r,a,m,.inl rfl⟩
  rw [e] at o
  exact o.imp Or.inl Or.inl

theorem physical76 (p : Valid F) (l : F.length ≤ 76) :
    Independent3 F ∨ ∃ X Y w, Cross F X Y w ∧ (∀ x, Foreign F x → x = X ∨ x = Y) ∧
      (Readers F X Y).length ≤ 4 ∧ ∀ r, ∀ a ∈ arrivals F r, a.2 ∈ Readers F X Y := by
  rcases dichotomy p l with h|⟨X,Y,w,z⟩
  · exact .inl h
  exact .inr ⟨_,_,_,z,fun _ => z.onlyTwo p,z.readers p⟩
end SpanX

end
end MC.Cut.Strip.Fold
