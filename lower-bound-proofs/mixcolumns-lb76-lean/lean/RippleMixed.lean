import RipplePrice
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

theorem basicOf (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F) :
    Basic F a :=
  ⟨(importedValue p m n).2.1,(importedValue p m n).2.2.1⟩

theorem vanish (p : Valid F) (e : Edit F ρ) (m : a ∈ arrivals F r)
    (n : signal F a ∉ stage F) : ρ (val a.2) = 0 := by
  obtain ⟨w,b,c,z,_⟩ := importedValue p m n
  obtain ⟨v,u,_,_⟩ := arrival.mp m
  have y := stageDisjoint p v u b c
  have l (x) (h : x ∈ stage F) (k : seeAt a.1 x = 0) :
      arm F ρ a.2 x = 0 := by
    by_cases t : x = 0
    · unfold arm;split; rfl;exact (e.stable _ h).trans t
    apply if_pos;refine ⟨h,fun d => t ?_⟩
    exact (d _ (List.mem_filter.mp u).1 (used u)).symm.trans k
  unfold seeAt val at z
  rw [e.rule _ v (nonstage u),Harbor.join,l _ b (by unfold seeAt;bv_decide),
    l _ c (by unfold seeAt;bv_decide)];simp

theorem freeChild (l : ρ (val a.2) = 0) (h : Follows F r a d) : removed F ρ d.2 := by
  have z : arm F ρ d.2 (val a.2) = 0 := by simp [arm,l]
  apply decide_eq_true;refine ⟨nonstage h.1.2.1,?_⟩
  rcases h.2.1 with u|u
  · rw [u] at z;exact .inr (.inr (.inl z))
  rw [u] at z;exact .inr (.inr (.inr (.inl z)))

theorem staysZero (e : Edit F ρ) (l : ρ (val a.2) = 0) (h : Child a.2 d.2)
    (v : a ∈ arrivals F r) (m : d ∈ arrivals F r) (p : Valid F) : ρ (val d.2) = 0 := by
  obtain ⟨w,u,_,n⟩ := arrival.mp m
  have x : rawIn F d.1 (val a.2) = 0 := if_neg (nonstage (arrival.mp v).2.1)
  have z : arm F ρ d.2 (val a.2) = 0 := by simp [arm,l]
  have off (T) (h : rawIn F d.1 T ≠ 0) : arm F ρ d.2 T = 0 := by
    have b := lostAt p u T h
    unfold Harbor.lost at b;split at b
    next l => exact if_pos l
    exact (h b.symm).elim
  rw [e.rule _ w (nonstage u),Harbor.join]
  unfold Flow.incoming at n
  rcases h with y|y
  · rw [←y,x] at n;rw [←y,z,off _ (by simpa using n)];simp
  rw [←y,x] at n;rw [←y,z,off _ (by simpa using n)];simp

theorem threeGone (p : Valid F) (e : Edit F ρ)
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d)
    (n : signal F a ∉ stage F) (k : ¬Basic F d) : 3 ≤ savings F ρ := by
  have u := (c a).mpr (.inl rfl);have v := (c d).mpr (.inr rfl)
  have ne : a.2 ≠ d.2 := by
    intro l;apply k;unfold Basic;rw [←l];exact basicOf p u n
  have diff : signal F a ≠ signal F d := by
    intro h;exact k (basicOf p v (h ▸ n))
  obtain ⟨_,wa⟩ := initial p c diff
  obtain ⟨_,wd⟩ := initial p (a:=d) (b':=a) (r:=r) (by intro i;rw [c,or_comm]) (Ne.symm diff)
  have extra : ∃ g ∈ F, g ≠ a.2 ∧ g ≠ d.2 ∧ removed F ρ g := by
    obtain ⟨z,h⟩ := wa.consumer
    have y := vanish p e u n
    have b : z.2 ≠ a.2 := fun l => irreflexive p (arrival.mp u).1 (by
      have := h.2.1;rwa [l] at this)
    by_cases t : z.2 = d.2
    · have child := h.2.1;rw [t] at child
      have r0 := staysZero e y child u v p
      obtain ⟨o,w⟩ := wd.consumer
      exact ⟨o.2,w.1.1,fun j => noCycle p wa.site.1 wd.site.1 child (by
        have := w.2.1;rwa [j] at this),fun j => irreflexive p wd.site.1 (by
        have := w.2.1;rwa [j] at this),freeChild r0 w⟩
    exact ⟨_,h.1.1,b,t,freeChild y h⟩
  obtain ⟨g,w,t,z,h⟩ := extra
  have a0 : a.2 ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨wa.site.1,e.saves p u⟩
  have d0 : d.2 ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨wd.site.1,e.saves p v⟩
  have g0 : g ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨w,h⟩
  exact subLen (show [g,a.2,d.2].Nodup by simp [t,z,ne])
    (ys:=F.filter (removed F ρ)) (List.cons_subset.mpr ⟨g0,List.cons_subset.mpr ⟨a0,List.cons_subset.mpr ⟨d0,by simp⟩⟩⟩)

end
end MC.Cut.Strip.Ripple
