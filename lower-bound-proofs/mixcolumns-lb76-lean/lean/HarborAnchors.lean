import HarborRegions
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

def Basic (F : List Gate) (a : Spot) := a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F

/-- A shared subcomputation crossing into a clean block has an entry
with two stage operands on a path used in both blocks. -/
theorem anchor (p : Valid F) (s : i ∈ positions) (t : j ∈ positions)
    (c : ¬crosses F (block j)) (k : block i ≠ block j) (m : x ∈ wires F)
    (u : usedAt F i x) (v : usedAt F j x) (n : x ∉ stage F) :
    ∃ a ∈ arrivals F (block i), Basic F a ∧ usedAt F j (val a.2) ∧ Leads F (val a.2) x := by
  let P := fun x => usedAt F i x → usedAt F j x → x ∉ stage F →
    ∃ a ∈ arrivals F (block i), Basic F a ∧ usedAt F j (val a.2) ∧ Leads F (val a.2) x
  suffices P x from this u v n
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun y z _ _ _ a => (a ((stageInfo p.fr).1 z)).elim
  intro g y l h z w b
  obtain ⟨l1,h1⟩ := p.closed _ y _ s z
  obtain ⟨l2,h2⟩ := p.closed _ y _ t w
  by_cases a : g.1 ∈ stage F
  · by_cases d : g.2 ∈ stage F
    · let r := place F (val g) i
      have q : r ∈ usesAt F g := charged s z b
      have e : block r = block i := blockPlace _ _ _
      have a0 := withinBlock p t c (tailVal (List.mem_map_of_mem y)) b w
      have o : Flow.incoming F r g ≠ 0 := by
        intro f
        have f1 : rest r (val g) = 0 := by
          rw [val,restXor];simpa only [Flow.incoming,rawIn,if_pos a,if_pos d] using f
        have f2 : seeAt r (val g) = val g := by unfold Flow.rest at f1;bv_decide
        have m := Flow.overlap (List.mem_filter.mp q).1 t (by rwa [e]) a0
        rw [f2] at m;exact b (keepAll y a d m p.ok.1 p.fr)
      exact ⟨(r,g),arrival.mpr ⟨y,q,e,o⟩,⟨a,d⟩,w,.here⟩
    obtain ⟨a,m,g,u,v⟩ := h h1 h2 d
    exact ⟨_,m,g,u,.via v y (.inr rfl)⟩
  obtain ⟨a,m,g,u,v⟩ := l l1 l2 a
  exact ⟨_,m,g,u,.via v y (.inl rfl)⟩

theorem dedicated (p : Valid F) (f : affected F = [r]) (e : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = b')
    (v : Hit F r a i) (w : Hit F r b' j) (k : block i ≠ block j) : Basic F a := by
  have m : a ∈ arrivals F r := (e _).mpr (.inl rfl)
  obtain ⟨l,u,t,_⟩ := arrival.mp m
  obtain ⟨d,y,b,h,_⟩ := anchor p (List.mem_filter.mp u).1 v.1 (clean f v.1 v.2.1)
    (by rw [t];exact Ne.symm v.2.1) (tailVal (List.mem_map_of_mem l)) (used u)
    v.2.2 (nonstage u)
  rw [t] at y
  have h1 : d = a ∨ d = b' := (e _).mp y
  rcases h1 with rfl|rfl
  · exact b
  exact (k (hitSame p f y ⟨v.1,v.2.1,h⟩ w)).elim

theorem basicViews (p : Valid F) (m : a ∈ arrivals F r) (h : Basic F a)
    (n : signal F a ∈ stage F) (u : i ∈ positions)
    (k : receives F a i) (f : affected F = [r]) (a0 : Hit F r a j) : block i ≠ r := by
  obtain ⟨w,b,y,z⟩ := arrival.mp m
  have s := (List.mem_filter.mp b).1
  have q : seeAt i (signal F a) = signal F a := Lens.intact u ((stageInfo p.fr).2.2.1 _ n) k.2
  have e : rest a.1 (val a.2) = signal F a := by
    rw [val,restXor];simp only [Portals.signal,Flow.incoming,rawIn,h.1,h.2,↓reduceIte]
  have d := hidden p m
  intro v
  have ne : a.1 ≠ i := by intro l;rw [l] at d;exact k.2 d
  rcases sameBlock s u ne (y.trans v.symm) with ⟨o,l⟩|⟨o,l⟩
  · have w0 : seeAt i (seeAt a.1 (val a.2)) = seeAt a.1 (val a.2) := by
      apply Echo.visibleUp _ (.inr ⟨o,l.symm⟩)
      unfold seeAt;bv_decide
    have vi : seeAt i (val a.2) = val a.2 := by
      unfold Flow.rest at e;unfold seeAt at e w0 q ⊢;bv_decide
    have vv := withinBlock p a0.1 (clean f a0.1 a0.2.1)
      (tailVal (List.mem_map_of_mem w)) (nonstage b) a0.2.2
    have g := Flow.overlap u a0.1 (by rw [v];exact Ne.symm a0.2.1) vv
    rw [vi] at g
    exact nonstage b (keepAll w h.1 h.2 g p.ok.1 p.fr)
  have := Echo.visibleUp q (.inr ⟨o,l.symm⟩)
  exact k.2 (q.trans (this.symm.trans d))

end
end MC.Cut.Strip.Harbor
