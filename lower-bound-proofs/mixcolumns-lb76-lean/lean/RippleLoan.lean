import RippleMixed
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

/-- Give all external users of this mixed mask the whole key
for a single gate, even across a low-to-high transfer. -/
theorem loan (p : Valid F) (f : affected F = [r]) (b : Build F P)
    (m : a ∈ arrivals F r) (n : signal F a ∉ stage F) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 1 ∧
      ∀ j, Hit F r a j → signal F a ∈ Bundle.stock Q j := by
  obtain ⟨z,l,w,_⟩ := importedValue p m n
  have y (j) (v : Hit F r a j) : seeAt j (signal F a) = signal F a := by
    rw [z];exact withinBlock p v.1 (Harbor.clean f v.1 v.2.1)
      (tailVal (List.mem_map_of_mem (arrival.mp m).1)) (nonstage (arrival.mp m).2.1) v.2.2
  by_cases h : ∃ i, Hit F r a i
  · obtain ⟨i,h⟩ := h
    have go (i) (s : Hit F r a i) (v : ∀ j, Hit F r a j → i ≤ j) :
        ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 1 ∧
          ∀ j, Hit F r a j → signal F a ∈ Bundle.stock Q j := by
      obtain ⟨Q,u,d,k,t⟩ := b.extendAt s.1
        (here P i (List.mem_cons_of_mem _ (b.cover l)))
        (here P i (List.mem_cons_of_mem _ (b.cover w)))
      have eq : signal F a ∈ Bundle.stock Q i := by rw [z];exact k
      refine ⟨Q,u,d,t,?_⟩
      intro j r1
      by_cases e : i = j
      · rwa [←e]
      have lt := v _ r1
      rcases sameBlock s.1 r1.1 e (hitSame p f m s r1) with ⟨a1,e1⟩|⟨_,o⟩
      · have j1 : j = 1 ∨ j = 4 := by simpa [dropHigh] using a1
        have g : Lens.window i &&& stripe j = 0 := by
          rw [e1];rcases j1 with rfl|rfl <;> decide
        have c := y _ s
        have o : signal F a &&& stripe j = 0 := by unfold seeAt at c;bv_decide
        exact List.mem_append_right _ (borrowStock Q a1 (e1 ▸ eq) o)
      omega
    by_cases c : ∃ j, Hit F r a j ∧ j < i
    · obtain ⟨j,g,y⟩ := c
      refine go j g ?_
      intro k b
      by_cases e : k = i
      · omega
      rcases sameBlock g.1 h.1 (by omega) (hitSame p f m g h) with m1|m1 <;>
        rcases sameBlock b.1 h.1 e (hitSame p f m b h) with m2|m2 <;> omega
    exact go i h (fun _ v => Nat.le_of_not_gt (fun o => c ⟨_,v,o⟩))
  exact ⟨P,b,stays _,by omega,fun _ v => (h ⟨_,v⟩).elim⟩

theorem inside (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F)
    (s : i ∈ positions) (e : block i = r) (k : receives F a i) :
    dropHigh i ∧ i-1 = a.1 ∧ seeAt i (signal F a) ∈ stage F := by
  obtain ⟨z,l,w,b,h⟩ := importedValue p m n
  obtain ⟨g,v,y,_⟩ := arrival.mp m
  have u := (List.mem_filter.mp v).1
  have ne : a.1 ≠ i := by intro f;subst i;exact k.2 (hidden p m)
  obtain ⟨d,t⟩ := (sameBlock u s ne (y.trans e.symm)).resolve_right (fun o => h o.1)
  refine ⟨d,t.symm,?_⟩
  have c := k.2
  have eq : seeAt i (signal F a) = seeAt i a.2.1 ^^^ seeAt i a.2.2 := by
    rw [z];exact (Lens.linear i a.2).symm
  rw [eq] at c ⊢
  by_cases x : seeAt i a.2.1 = 0
  · rw [x] at c ⊢;simp at c ⊢;exact (baseMem p s w).resolve_left c
  by_cases q : seeAt i a.2.2 = 0
  · rw [q];simp;exact (baseMem p s l).resolve_left x
  have i1 : i=1 ∨ i=4 := by simpa [dropHigh] using d
  have r0 : Lens.window i = Lens.window a.1 ||| stripe i := by
    rw [t];rcases i1 with rfl|rfl <;> decide
  have r1 := Lens.intact s ((stageInfo p.fr).2.2.1 _ l) x
  have r2 := Lens.intact s ((stageInfo p.fr).2.2.1 _ w) q
  apply False.elim;apply nonstage v;apply keepAll g l w _ p.ok.1 p.fr
  apply laneOf s
  unfold seeAt at b r1 r2;unfold val at b ⊢;bv_decide

end
end MC.Cut.Strip.Ripple
