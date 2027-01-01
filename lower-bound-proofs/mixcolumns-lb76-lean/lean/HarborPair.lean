import HarborAnchors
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

theorem pairUsed (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,b']) :
    (∃ k ∈ blocks, Cluster F r k) ∨
     ∃ i j, Hit F r a i ∧ Hit F r b' j ∧ block i ≠ block j := by
  have z (k) (x : k ∈ blocks) (y : ∀ i, Hit F r a i → block i = k)
      (w : ∀ i, Hit F r b' i → block i = k) : ∃ k ∈ blocks, Cluster F r k := by
    refine ⟨k,x,?_⟩
    intro c m
    simp only [e,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact y
    exact w
  by_cases u : ∃ i, Hit F r a i
  · obtain ⟨i,u⟩ := u
    by_cases h : ∃ j, Hit F r b' j ∧ block i ≠ block j
    · obtain ⟨j,a,b⟩ := h;exact .inr ⟨i,j,u,a,b⟩
    exact .inl (z _ (blockMem u.1) (fun _ v => hitSame p f (by simp [e]) v u)
      (fun j v => Classical.byContradiction fun n => h ⟨_,v,Ne.symm n⟩))
  left
  by_cases h : ∃ j, Hit F r b' j
  · obtain ⟨j,h⟩ := h
    exact z _ (blockMem h.1) (fun _ v => (u ⟨_,v⟩).elim)
      (fun _ v => hitSame p f (by simp [e]) v h)
  exact z 0 (by decide) (fun _ v => (u ⟨_,v⟩).elim) (fun _ v => (h ⟨_,v⟩).elim)

theorem singleRaw (p : Valid F) (m : a ∈ arrivals F r) (l : signal F a ∈ stage F) :
    (rawIn F a.1 a.2.1 = 0 ∧ rawIn F a.1 a.2.2 = a.2.2) ∨
    (rawIn F a.1 a.2.2 = 0 ∧ rawIn F a.1 a.2.1 = a.2.1) := by
  obtain ⟨_,v,_,y⟩ := arrival.mp m
  have t := (List.mem_filter.mp v).1
  rcases rawCases p t a.2.1 with s|⟨_,s⟩ <;> rcases rawCases p t a.2.2 with h|⟨_,h⟩
  · simp [Flow.incoming,s,h] at y
  · exact .inl ⟨s,h⟩
  · exact .inr ⟨h,s⟩
  exact (nonstage v (by simpa only [Portals.signal,Flow.incoming,s,h,val] using l)).elim

theorem distinct (p : Valid F) (m : a ∈ arrivals F r) (n : b' ∈ arrivals F r)
    (x : signal F a ∈ stage F) (y : signal F b' ∈ stage F)
    (ne : signal F a ≠ signal F b') : a.2 ≠ b'.2 := by
  intro eq
  obtain ⟨w,u,h,_⟩ := arrival.mp m
  obtain ⟨_,v,d,_⟩ := arrival.mp n
  have s := (List.mem_filter.mp u).1
  have t := (List.mem_filter.mp v).1
  have down (i j : Nat) (c : dropHigh j) (l : i = j-1) (x : Mask)
      (z : rawIn F i x = 0) : rawIn F j x = 0 := by
    apply Classical.byContradiction;intro b
    obtain ⟨t,h⟩ := bitOf b
    obtain ⟨a,d,k⟩ := rawBit.mp h
    have e : (rawIn F i x).getLsbD t := rawBit.mpr ⟨a,l.symm ▸ prevAway c d,k⟩
    rw [z] at e;simp at e
  have z := singleRaw p m x;have z' := singleRaw p n y
  rw [←eq] at z'
  apply ne;unfold Portals.signal Flow.incoming;rw [←eq]
  by_cases e : a.1 = b'.1
  · rw [e]
  obtain ⟨nz,nz'⟩ := nz p.ok.1 p.fr w
  rcases sameBlock s t e (h.trans d.symm) with ⟨c,l⟩|⟨c,l⟩
  · rcases z with ⟨a,b⟩|⟨a,b⟩ <;> have k := down _ _ c l _ a <;> bv_decide
  rcases z' with ⟨a,b⟩|⟨a,b⟩ <;> have k := down _ _ c l _ a <;> bv_decide

end
end MC.Cut.Strip.Harbor
