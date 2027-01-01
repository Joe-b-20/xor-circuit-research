import RipplePrices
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

def changed (ρ : Mask → Mask) := (positions.map (damages ρ)).sum

theorem together (b : Build F P) (l : x ∈ stage F) (t : y ∈ stage F)
    (n : ¬singleLane (x ^^^ y)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 1 ∧
      ∀ j ∈ positions, seeAt j (x ^^^ y) = x ^^^ y → x ^^^ y ∈ Bundle.stock Q j := by
  let V := fun i => seeAt i (x ^^^ y) = x ^^^ y
  have go (i) (s : i ∈ positions) (a : V i) (k : ∀ j ∈ positions, V j → i ≤ j) :
      ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 1 ∧
        ∀ j ∈ positions, V j → x ^^^ y ∈ Bundle.stock Q j := by
    obtain ⟨Q,c,v,h,d⟩ := b.extendAt s (here P i (List.mem_cons_of_mem _ (b.cover l)))
      (here P i (List.mem_cons_of_mem _ (b.cover t)))
    refine ⟨Q,c,v,d,?_⟩
    intro j w e
    by_cases z : i = j
    · rwa [←z]
    have r := k j w e
    have m : block i = block j := by
      apply Classical.byContradiction;intro ne
      have l := Flow.overlap s w ne e;unfold V at a;rw [a] at l;exact n l
    rcases sameBlock s w z m with ⟨o,rfl⟩|⟨_,o⟩
    · have u : j=1 ∨ j=4 := by simpa [dropHigh] using o
      have g : Lens.window (j-1) &&& stripe j = 0 := by rcases u with rfl|rfl <;> decide
      exact List.mem_append_right _ (borrowStock Q o h (by unfold V seeAt at a;bv_decide))
    omega
  by_cases h : ∃ i ∈ positions, V i
  · obtain ⟨i,s,v⟩ := h
    suffices ∀ i ∈ positions, V i → ∃ j ∈ positions, V j ∧ ∀ k ∈ positions, V k → j ≤ k by
      obtain ⟨j,a,w,k⟩ := this _ s v
      exact go _ a w k
    intro i;induction i using Nat.strongRecOn with
    | ind i ih =>
      intro s m
      by_cases y : ∃ j ∈ positions, V j ∧ j < i
      · obtain ⟨j,u,w,d⟩ := y;exact ih _ d u w
      exact ⟨_,s,m,fun _ l h => Nat.le_of_not_gt (fun c => y ⟨_,l,h,c⟩)⟩
  exact ⟨P,b,stays _,by omega,fun _ t w => (h ⟨_,t,w⟩).elim⟩

theorem damagePrice (p : Valid F) (e : Edit F ρ) (l : x ∈ stage F) (t : y ∈ stage F)
    (n : ¬singleLane (x ^^^ y)) (g : ∀ i ∈ positions, ∀ z ∈ primary (col i), plane x y (diff ρ z)) :
    88 + savings F ρ ≤ F.length + changed ρ + 1 := by
  obtain ⟨P,b,u,k⟩ := e.allocation p
  obtain ⟨Q,c,v,r,w⟩ := together b l t n
  have a (i) (s : i ∈ positions) : Makes (Bundle.stock Q i) i (damages ρ i) := by
    have supply := (b.stock u i s).trans (v.store _)
    have out (z) (m : z ∈ primary (col i)) := supply (haveOutput p ρ s m)
    have keys (z) (m : z ∈ wrong ρ i) : diff ρ z ∈ Bundle.stock Q i := by
      have a := (List.mem_filter.mp m).1
      rcases g _ s _ a with h|h|h|h <;> rw [h]
      · exact here Q i List.mem_cons_self
      · exact here Q i (List.mem_cons_of_mem _ (c.cover l))
      · exact here Q i (List.mem_cons_of_mem _ (c.cover t))
      apply w _ s
      have vz := dest s a
      have vt : seeAt i (ρ z) = ρ z := by
        by_cases a1 : z ∈ stage F
        · rw [e.stable _ a1];exact vz
        exact e.fits p (p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 a)) a1 _ s (selected a)
      unfold Harbor.diff at h;unfold seeAt at vz vt ⊢;bv_decide
    have := byKeys (G:=[]) out True.intro keys
    simpa using this
  have h := c.finishOn (S:=Bundle.stock Q) (B:=damages ρ) (fun _ _ => List.Subset.refl _) a
  unfold changed;omega

theorem planeProjection (p : Valid F) (s : i ∈ positions) (l : x ∈ stage F)
    (t : y ∈ stage F) (z : plane x y T) : plane x y (seeAt i T) := by
  have c (x) (m : x ∈ stage F) : seeAt i x = 0 ∨ seeAt i x = x := by
    by_cases n : seeAt i x = 0
    · exact .inl n
    exact .inr (Lens.intact s ((stageInfo p.fr).2.2.1 _ m) n)
  have u := c _ l;have v := c _ t
  unfold plane at z ⊢;unfold seeAt at u v ⊢;bv_decide

theorem planePrice (p : Valid F) (e : Edit F ρ) (f : affected F = [r])
    (l : x ∈ stage F) (t : y ∈ stage F) (n : ¬singleLane (x ^^^ y))
    (h : ∀ a ∈ arrivals F r, plane x y (signal F a)) :
    88 + savings F ρ ≤ F.length + changed ρ + 1 := by
  refine damagePrice p e l t n ?_
  intro i s z m
  apply e.outputSpan p s (planeSpace _ _) _ m
  intro g w k _
  apply planeProjection p s l t
  by_cases b : leak F g = 0
  · exact .inl b
  obtain ⟨i,d,v⟩ := erasedAt p f w k b
  rw [←v];exact h _ d

end
end MC.Cut.Strip.Ripple
