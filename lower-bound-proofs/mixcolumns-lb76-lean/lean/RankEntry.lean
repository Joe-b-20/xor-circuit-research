import RankTotal
import SpanFloor
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Harbor Portals Flow Trail
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
open Classical
variable {F G : List Gate} {ρ : Mask → Mask} {g : Gate} {x : Mask} {i j t : Nat}

theorem paidOmission (p : Valid F) (n : val g ∉ stage F) (o : omitArm F g x) :
    ∃ j ∈ usesAt F g, rawIn F j x = x ∧ x ≠ 0 := by
  obtain ⟨a,b⟩ := o
  have m : ∃ i ∈ positions, usedAt F i (val g) ∧ seeAt i x ≠ x := by
    apply Classical.byContradiction;intro k
    exact b (fun i s u => Classical.byContradiction (fun h => k ⟨i,s,u,h⟩))
  obtain ⟨i,s,u,d⟩ := m
  have c := charged s u n
  have v : seeAt (place F (val g) i) x ≠ x := by
    have r : Lens.window (place F (val g) i) &&& Lens.window i =
        Lens.window (place F (val g) i) := by
      unfold place;split
      next z =>
        have h : i = 1 ∨ i = 4 := by simpa [dropHigh] using z.1
        rcases h with rfl|rfl <;> decide
      simp
    intro y;apply d
    unfold seeAt at y ⊢;bv_decide
  have y := (splitStage p (List.mem_filter.mp c).1 a).resolve_left (by
    intro eq;apply v;unfold Flow.rest at eq;bv_decide)
  exact ⟨_,c,by simp [rawIn,a,y],fun z => d (by simp [seeAt,z])⟩

theorem asBand (p : Valid F) (s : t ∈ positions) (h : ∀ r, Ripple.InStripe F r t) :
    Band F t := by
  intro g m n x a o
  obtain ⟨j,u,e,nz⟩ := paidOmission p n o
  have z : localTo t (Flow.incoming F j g) := by
    by_cases w : Flow.incoming F j g = 0
    · simp [w,localTo]
    exact h _ (j,g) (arrival.mpr ⟨m,u,rfl,w⟩)
  have k := (List.mem_filter.mp u).1
  have both (b : g.1 ∈ stage F) (c : g.2 ∈ stage F)
      (l : rawIn F j g.1 = g.1) (r : rawIn F j g.2 = g.2) : False := by
    rw [Flow.incoming,l,r] at z
    exact n (keepAll m b c (laneOf s z) p.ok.1 p.fr)
  rcases a with rfl|rfl
  · rcases rawCases p k g.2 with d|⟨b,f⟩
    · simpa [Flow.incoming,e,d] using z
    exact (both o.1 b e f).elim
  rcases rawCases p k g.1 with d|⟨b,f⟩
  · simpa [Flow.incoming,d,e] using z
  exact (both b o.1 f e).elim

theorem fromBand (p : Valid F) (h : Band F t) : ∀ r, Ripple.InStripe F r t := by
  intro r a m
  obtain ⟨b,u,_,_⟩ := arrival.mp m
  obtain ⟨s,w⟩ := List.mem_filter.mp u
  have k := (Bool.and_eq_true_iff.mp w).1
  have side (x) (e : x = a.2.1 ∨ x = a.2.2) : localTo t (rawIn F a.1 x) := by
    rcases rawCases p s x with z|⟨l,z⟩
    · simp [z,localTo]
    by_cases c : x = 0
    · rw [z,c];simp [localTo]
    rw [z];refine h _ b (nonstage u) _ e ⟨l,?_⟩
    intro y;apply c
    rw [←z];simp [rawIn,l,Flow.rest,y _ s k]
  have l := side _ (.inl rfl)
  have r := side _ (.inr rfl)
  unfold Portals.signal Flow.incoming;unfold localTo at *;bv_decide

theorem seven78 (p : Valid F) (q : Fold.SpanX.Seven F) : 78 ≤ F.length :=
  band78 p (asBand p (by decide) q)

theorem outside77 (p : Valid F) (l : F.length ≤ 77) :
    ∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a) := by
  apply Classical.byContradiction;intro n
  have := seven78 p (fun r a m => Classical.byContradiction (fun k => n ⟨r,a,m,k⟩))
  omega
end
end MC.Cut.Strip.RankEdit
