import NibFit

namespace MC.Cut.Strip.Fold.Triad.TwoGap
set_option maxHeartbeats 1500000
variable {L K : List Nib} {b v x y : Nib}

/-- On the span of an independent list, this is the coefficient of b. -/
def nibChi (L : List Nib) (b x : Nib) : Bool :=
  decide (x ∉ nibSums (L.erase b))

theorem nibChiTrue : nibChi L b x = true ↔ x ∉ nibSums (L.erase b) :=
  decide_eq_true_iff

theorem nibChiFalse : nibChi L b x = false ↔ x ∈ nibSums (L.erase b) := by
  simp [nibChi]

theorem nibChiZero (L : List Nib) (b : Nib) : nibChi L b 0 = false :=
  nibChiFalse.mpr (nibZero _)

theorem nibChiOther (mx : x ∈ L) (ne : x ≠ b) : nibChi L b x = false :=
  nibChiFalse.mpr (nibIncl ((List.mem_erase_of_ne ne).mpr mx))

theorem nibSpanMono (s : K ⊆ L) : nibSums K ⊆ nibSums L :=
  nibClosure (fun _ h => nibIncl (s h))

theorem nibIndependentSublist (s : K.Sublist L) (nd : (nibSums L).Nodup) :
    (nibSums K).Nodup := by
  induction s with
  | slnil => exact nd
  | cons _ _ ih => exact ih (independentConsNib.mp nd).2
  | cons₂ _ t ih =>
    obtain ⟨u,w⟩ := independentConsNib.mp nd
    exact independentConsNib.mpr ⟨fun h => u (nibSpanMono t.subset h),ih w⟩

private theorem nibChiLift {a : Nib} (abs : a ∉ nibSums L)
    (mx : x ∈ nibSums L) (h : nibChi L b x) : nibChi (a :: L) b x := by
  have diff : a ≠ b := by
    intro e
    have nb : b ∉ L := fun m => abs (e.symm ▸ nibIncl m)
    exact nibChiTrue.mp h (by rw [List.erase_of_not_mem nb];exact mx)
  apply nibChiTrue.mpr
  rw [List.erase_cons_tail (by simpa using diff)]
  intro t
  rcases List.mem_append.mp t with u|u
  · exact nibChiTrue.mp h u
  obtain ⟨y,my,eq⟩ := List.mem_map.mp u
  apply abs
  rw [show a = x ^^^ y by bv_decide]
  exact nibAdd mx (nibSpanMono List.erase_subset my)

theorem nibChiSelf (nd : (nibSums L).Nodup) (mb : b ∈ L) : nibChi L b b := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨u,w⟩ := independentConsNib.mp nd
    rcases List.mem_cons.mp mb with rfl|m
    · exact nibChiTrue.mpr (by rw [List.erase_cons_head];exact u)
    exact nibChiLift u (nibIncl m) (ih w m)

theorem nibChiOnBasis (nd : (nibSums L).Nodup) (mx : x ∈ L) :
    nibChi L b x = (x == b) := by
  by_cases e : x = b
  · subst b
    simp [nibChiSelf nd mx]
  simp [nibChiOther mx e,e]

/-- A nonzero coefficient is exactly what permits replacement. -/
theorem nibExchange (nd : (nibSums L).Nodup) (h : nibChi L b v) :
    (nibSums (v :: L.erase b)).Nodup :=
  independentConsNib.mpr ⟨nibChiTrue.mp h,nibIndependentSublist List.erase_sublist nd⟩

theorem nibChiRemove (mb : b ∈ L) (mx : x ∈ nibSums L) (h : nibChi L b x) :
    x ^^^ b ∈ nibSums (L.erase b) := by
  have s := nibSpanMono (List.perm_cons_erase mb).subset mx
  rcases List.mem_append.mp s with u|u
  · exact (nibChiTrue.mp h u).elim
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp u
  rw [show x ^^^ b = v by bv_decide]
  exact mv

theorem nibChiAdd (mb : b ∈ L) (mx : x ∈ nibSums L) (my : y ∈ nibSums L) :
    nibChi L b (x ^^^ y) = (nibChi L b x ^^ nibChi L b y) := by
  cases a : nibChi L b x <;> cases c : nibChi L b y
  · exact nibChiFalse.mpr (nibAdd (nibChiFalse.mp a) (nibChiFalse.mp c))
  · apply nibChiTrue.mpr
    intro d
    apply nibChiTrue.mp c
    rw [show y = x ^^^ (x ^^^ y) by bv_decide]
    exact nibAdd (nibChiFalse.mp a) d
  · apply nibChiTrue.mpr
    intro d
    apply nibChiTrue.mp a
    rw [show x = (x ^^^ y) ^^^ y by bv_decide]
    exact nibAdd d (nibChiFalse.mp c)
  apply nibChiFalse.mpr
  rw [show x ^^^ y = (x ^^^ b) ^^^ (y ^^^ b) by bv_decide]
  exact nibAdd (nibChiRemove mb mx a) (nibChiRemove mb my c)

/-- Exchanging a generator for a vector in the span with coefficient one
preserves exactly the span, even for a dependent generating list. -/
theorem nibExchangeSpan (mb : b ∈ L) (mv : v ∈ nibSums L) (h : nibChi L b v) :
    x ∈ nibSums (v :: L.erase b) ↔ x ∈ nibSums L := by
  constructor
  · exact fun hx => nibClosure (List.cons_subset.mpr
      ⟨mv,fun _ m => nibIncl (List.mem_of_mem_erase m)⟩) hx
  intro hx
  have u : b ∈ nibSums (v :: L.erase b) := by
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_,nibChiRemove mb mv h,by bv_decide⟩
  refine nibClosure (L:=L) ?_ hx
  intro a ma
  by_cases e : a = b
  · exact e.symm ▸ u
  exact List.mem_append.mpr (.inl (nibChiFalse.mp (nibChiOther ma e)))

/-- Some basis coefficient detects each nonzero vector in the span. -/
theorem nibChiExists (nd : (nibSums L).Nodup) (mx : x ∈ nibSums L) (nz : x ≠ 0) :
    ∃ b ∈ L, nibChi L b x := by
  induction L with
  | nil => exact (nz (List.mem_singleton.mp mx)).elim
  | cons a L ih =>
    by_cases m : x ∈ nibSums L
    · obtain ⟨u,w⟩ := independentConsNib.mp nd
      obtain ⟨b,mb,h⟩ := ih w m
      exact ⟨b,List.mem_cons_of_mem _ mb,nibChiLift u m h⟩
    exact ⟨a,List.mem_cons_self,nibChiTrue.mpr (by rw [List.erase_cons_head];exact m)⟩

theorem nibChiSeparate (nd : (nibSums L).Nodup) (mx : x ∈ nibSums L)
    (my : y ∈ nibSums L) (ne : x ≠ y) : ∃ b ∈ L, nibChi L b x ≠ nibChi L b y := by
  obtain ⟨b,mb,h⟩ := nibChiExists nd (nibAdd mx my) (by bv_decide)
  rw [nibChiAdd mb mx my] at h
  exact ⟨b,mb,fun e => by simp [e] at h⟩

end MC.Cut.Strip.Fold.Triad.TwoGap
