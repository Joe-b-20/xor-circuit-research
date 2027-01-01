import RippleLoan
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

theorem externalFull (p : Valid F) (f : affected F = [r]) (m : a ∈ arrivals F r)
    (n : signal F a ∉ stage F) (v : Hit F r a j) : seeAt j (signal F a) = signal F a := by
  rw [(importedValue p m n).1]
  exact withinBlock p v.1 (Harbor.clean f v.1 v.2.1)
    (tailVal (List.mem_map_of_mem (arrival.mp m).1)) (nonstage (arrival.mp m).2.1) v.2.2

theorem partLane (p : Valid F) (f : affected F = [r]) (m : a ∈ arrivals F r)
    (n : signal F a ∉ stage F) :
    ∃ s ∈ positions, ¬Portals.view a.1 s ∧ ∀ i ∈ positions, receives F a i → Portals.view i s := by
  obtain ⟨w,u,y,_⟩ := arrival.mp m
  have v := (List.mem_filter.mp u).1
  have k : ∃ x ∈ stage F, x ≠ 0 ∧ seeAt a.1 x = 0 ∧
      ∀ i ∈ positions, receives F a i → seeAt i x = x := by
    by_cases e : ∃ j ∈ positions, block j = r ∧ receives F a j
    · obtain ⟨j,s,u,t⟩ := e
      obtain ⟨_,l,d⟩ := inside p m n s u t
      refine ⟨_,d,t.2,?_,?_⟩
      · have z := Harbor.hidden p m;unfold seeAt at z ⊢;bv_decide
      intro i h b
      by_cases g : block i = r
      · have q := (inside p m n h g b).2.1
        have z : i = j := by
          have o := (inside p m n h g b).1;have a1 := (inside p m n s u t).1
          simp [dropHigh] at o a1;omega
        rw [z];unfold seeAt;bv_decide
      have y := externalFull p f m n ⟨h,g,b.1⟩;unfold seeAt at y ⊢;bv_decide
    obtain ⟨z,b,d,_⟩ := importedValue p m n
    have r1 := stageDisjoint p w u b d
    have r2 := Harbor.hidden p m
    rw [z] at r2;unfold seeAt val at r2
    refine ⟨_,b,(nz p.ok.1 p.fr w).1,by unfold seeAt;bv_decide,?_⟩
    intro i h b
    have y := externalFull p f m n (j:=i) ⟨h,fun k => e ⟨_,h,k,b⟩,b.1⟩
    rw [z] at y;unfold seeAt val at y;unfold seeAt;bv_decide
  obtain ⟨x,l,d,z,h⟩ := k
  obtain ⟨s,o,t⟩ := laneStage p l d
  refine ⟨s,o,?_,?_⟩
  · intro c;rw [viewLaw v o t,if_pos c] at z;exact d z
  intro i s a
  have b := h _ s a
  apply Classical.byContradiction;intro u
  rw [viewLaw s o t,if_neg u] at b;exact d b.symm

def correction (F : List Gate) (a : Spot) (i : Nat) :=
  if receives F a i then seeAt i (signal F a) else 0

theorem correct2 (p : Valid F) (f : affected F = [r]) (e : Edit F ρ)
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d) (s : i ∈ positions)
    (m : x ∈ primary (col i)) :
    plane (correction F a i) (correction F d i) (diff ρ x) := by
  apply e.outputSpan p s (planeSpace _ _) _ m
  intro g mg n j
  by_cases d : seeAt i (leak F g) = 0
  · exact .inl d
  have ne : leak F g ≠ 0 := by intro k;apply d;simp [seeAt,k]
  obtain ⟨k,z,h⟩ := erasedAt p f mg n ne
  have b : receives F (k,g) i := ⟨j,by rwa [h]⟩
  have A : seeAt i (leak F g) = correction F (k,g) i := by rw [correction,if_pos b,h]
  rw [A];rcases (c _).mp z with rfl|rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr (.inl rfl))

end
end MC.Cut.Strip.Ripple
