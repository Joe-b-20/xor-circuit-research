import ArchResult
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
theorem bit_inter {a b c d x : Mask}
    (z : a &&& b &&& c &&& ~~~d = 0)
    (A : (x ^^^ (x &&& a)) &&& d = (x ^^^ (x &&& a)))
    (B : (x ^^^ (x &&& b)) &&& d = (x ^^^ (x &&& b)))
    (C : (x ^^^ (x &&& c)) &&& d = (x ^^^ (x &&& c))) : x &&& d = x := by
  bv_decide
def Only (F : List Gate) (t : Nat) := ∀ x, Foreign F x → localTo t x

theorem Only.signals (q : Only F t) (r : Nat) : Ripple.InStripe F r t := by
  intro a m
  apply (Ripple.oneSpace t).2
  · by_cases d : rawIn F a.1 a.2.1 = 0
    · rw [d];exact (Ripple.oneSpace t).1
    exact q _ ⟨d,r,a,m,.inl rfl⟩
  by_cases d : rawIn F a.1 a.2.2 = 0
  · rw [d];exact (Ripple.oneSpace t).1
  exact q _ ⟨d,r,a,m,.inr rfl⟩

def joint (t i j k : Nat) :=
  Lens.window i &&& Lens.window j &&& Lens.window k &&& ~~~stripe t ≠ 0
instance (t i j k : Nat) : Decidable (joint t i j k) := by unfold joint;infer_instance

theorem intersection {b : Nat} (p : Valid F) (w : t ∈ positions)
    (q : ∀ r, Ripple.InStripe F r t)
    (si : i ∈ positions) (sj : j ∈ positions) (sb : b ∈ positions)
    (m : x ∈ wires F) (n : x ∉ stage F)
    (ui : usedAt F i x) (uj : usedAt F j x) (ub : usedAt F b x) : joint t i j b := by
  intro z
  let P := fun y => usedAt F i y → usedAt F j y → usedAt F b y → y ∈ stage F
  suffices P x from n (this ui uj ub)
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ d _ _ _ _ => (stageInfo p.fr).1 d
  intro g h a c d f l
  apply Classical.byContradiction;intro e
  obtain ⟨t1,t2⟩ := p.closed _ h _ si d
  obtain ⟨v1,v2⟩ := p.closed _ h _ sj f
  obtain ⟨w1,w2⟩ := p.closed _ h _ sb l
  have ym : val g ∈ wires F := tailVal (List.mem_map_of_mem h)
  have A := Portals.span p (Ripple.oneSpace t) (q (block i)) i si rfl _ ym d e
  have B := Portals.span p (Ripple.oneSpace t) (q (block j)) j sj rfl _ ym f e
  have C := Portals.span p (Ripple.oneSpace t) (q (block b)) b sb rfl _ ym l e
  apply e (keepAll h (a t1 v1 w1) (c t2 v2 w2) (laneOf w ?_) p.ok.1 p.fr)
  unfold localTo Flow.rest seeAt at A B C
  exact bit_inter z A B C

def Impact (F : List Gate) (t j i : Nat) (g : Gate) :=
  (i,g) ∈ arrivals F (block i) ∧ usedAt F j (val g) ∧ Portals.view j t

theorem Only.dark (p : Valid F) (w : t ∈ positions) (q : Only F t)
    (m : a ∈ arrivals F r) : ¬Portals.view a.1 t := by
  intro h
  have y := Harbor.hidden p m
  rw [viewLaw (List.mem_filter.mp (arrival.mp m).2.1).1 w (q.signals r _ m),if_pos h] at y
  exact (arrival.mp m).2.2.2 y

theorem pairTable : ∀ i ∈ positions, ∀ j ∈ positions,
    ¬Portals.view i 7 → Portals.view j 7 → joint 7 i j j →
    (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 7) := by
  native_decide

theorem sites (p : Valid F) (q : Only F 7) (s : j ∈ positions) (u : Impact F 7 j i g) :
    (i = 2 ∧ (j = 1 ∨ j = 3 ∨ j = 4)) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 7) := by
  have H : (i,g) ∈ arrivals F (block i) := u.1
  have m : g ∈ F := (arrival.mp H).1
  have v : i ∈ usesAt F g := (arrival.mp H).2.1
  have a : i ∈ positions := (List.mem_filter.mp v).1
  have d : ¬Portals.view i 7 := Only.dark (a:=(i,g)) p (by decide : 7 ∈ positions) q H
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have U : usedAt F i (val g) := Trail.used v
  have y : joint 7 i j j := intersection (x:=val g) p (by decide : 7 ∈ positions)
    (Only.signals q) a s s w (nonstage v) U u.2.1 u.2.1
  exact pairTable i a j s d u.2.2 y
end SpanX

end
end MC.Cut.Strip.Fold
