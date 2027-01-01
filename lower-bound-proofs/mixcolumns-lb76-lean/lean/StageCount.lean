import SeparationResult
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {x y : Mask} {i : Nat}

def direct (F : List Gate) := Exterior.shortRows.filter fun x =>
  (stage F).any fun y => (stage F).contains (x ^^^ y)

def readyRows (i : Nat) (d : Dict) :=
  (primary (col i)).filter fun x => decide (inside (nib i x) d)

private theorem ready (p : Routes.Valid F) (m : x ∈ primary (col i))
    (hi : i = 5 ∨ i = 6) (l : y ∈ stage F) (r : x ^^^ y ∈ stage F) :
    x ∈ readyRows i (MC.Cut.book i (stage F)) := by
  have pi : i ∈ positions := by rcases hi with rfl|rfl <;> decide
  have ne : x &&& stripe i ≠ x := by
    have all : [5,6].all (fun (k : Nat) =>
        (primary (col k)).all fun a => decide (a &&& stripe k ≠ a)) := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp all i (by simpa using hi)) x m)
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ?_⟩
  by_cases a : nib i y = 0
  · have b := booked i r
    simpa only [nibXor,a,show ∀ z : Nib, z ^^^ (0 : Nib) = z by decide] using b
  by_cases b : nib i (x ^^^ y) = 0
  · have q : nib i x = nib i y := by rw [nibXor] at b;bv_decide
    rw [q];exact booked i l
  have j := (stageInfo p.fr).2.2.1
  have u := j _ l _ pi a
  have v := j _ r _ pi b
  unfold localTo at u v
  exact (ne (by bv_decide)).elim

private theorem directRows (p : Routes.Valid F) :
    (direct F).length ≤ (readyRows 5 (MC.Cut.book 5 (stage F))).length +
      (readyRows 6 (MC.Cut.book 6 (stage F))).length := by
  rw [← List.length_append]
  have nd : (direct F).Nodup := (show Exterior.shortRows.Nodup by native_decide).filter _
  apply subLen nd
  intro x m
  obtain ⟨m,t⟩ := List.mem_filter.mp m
  obtain ⟨y,l,r⟩ := List.any_eq_true.mp t
  have k := List.contains_iff_mem.mp r
  apply List.mem_append.mpr
  rcases List.mem_append.mp m with j|j
  · exact .inl (ready p j (.inl rfl) l k)
  exact .inr (ready p j (.inr rfl) l k)

/-- Twice the gain plus every available output triple costs at most the
dictionary price plus one. Checked for all 2048 dictionaries per stripe. -/
private theorem dictionary :
    ∀ i ∈ [4,5,6], ∀ d : Dict,
      2 * Back.X .endB d + (readyRows i d).length ≤ MC.Cut.cost d + 1 := by native_decide

private theorem rowBound {P : Bundle.Plan} (p : Bundle.Valid P) (hi : i ∈ [4,5,6]) :
    2 * Bundle.Stage.gain P i + (readyRows i (MC.Cut.book i (stage P.root))).length ≤
      Joint.paid P.root i + 1 := by
  have m := (show [4,5,6] ⊆ positions by decide) hi
  exact Nat.le_trans (dictionary i hi _) (Nat.add_le_add_right (Bundle.entryPrice p.fr m) 1)

theorem directBound (p : Routes.Valid F) (s : Plan88 F) :
    7 + (direct F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 := by
  obtain ⟨P,rfl,t,e⟩ := s
  have d := directRows p
  have a := rowBound t (i:=4) (by decide)
  have b := rowBound t (i:=5) (by decide)
  have c := rowBound t (i:=6) (by decide)
  obtain ⟨_,_,_,_,g⟩ := Bundle.Stage.paidGains t (Nat.le_of_eq e)
  omega

/-- If a stripe feeds its successor, its predecessor must provide inner gain
at least one. That rules out the one-nontriple dictionary at gain one. -/
private theorem readyInner : ∀ i ∈ [4,5,6], ∀ d : Dict,
    1 ≤ Back.X .innerB d → 1 + Back.X .endB d + (readyRows i d).length ≤ MC.Cut.cost d := by
  native_decide

private theorem rowInner {P : Bundle.Plan} {k : Nat}
    (p : Bundle.Valid P) (h : Bundle.totalCost P ≤ 88) (hi : i ∈ [4,5,6])
    (m : k ∈ [5,6,7]) (e : prev k = i)
    (f : Zones.feeds (Bundle.W P k)) :
    1 + Bundle.Stage.gain P i + (readyRows i (MC.Cut.book i (stage P.root))).length ≤
      Joint.paid P.root i := by
  have s := Bundle.Stage.shape88 p h
  have low : Bundle.Stage.blockCost P k ≤ 11 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact s.five_hi
    · exact s.six_hi
    exact s.seven_hi
  have q := (Bundle.Stage.linkCost p (List.mem_cons_of_mem 2 m)).2.2 f
  rw [e] at q
  have j := (show [4,5,6] ⊆ positions by decide) hi
  exact Nat.le_trans (readyInner _ hi (Bundle.W P i) (by omega)) (Bundle.entryPrice p.fr j)

/-- When stripe seven is fed, every directly available fifth or sixth
row requires another paid value above the eight mandatory payments. -/
theorem fedReadyBound (_p : Routes.Valid F) (s : Plan88 F)
    (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    8 + (readyRows 5 (MC.Cut.book 5 (stage F))).length +
    (readyRows 6 (MC.Cut.book 6 (stage F))).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 := by
  obtain ⟨P,rfl,t,e⟩ := s
  have h := Nat.le_of_eq e
  have a := rowBound t (i:=4) (by decide)
  have b := rowBound t (i:=5) (by decide)
  have c := rowBound t (i:=6) (by decide)
  obtain ⟨_,_,_,_,g⟩ := Bundle.Stage.paidGains t h
  have y := Bundle.Stage.gainBound t (i:=5) (by decide)
  have z := Bundle.Stage.gainBound t (i:=6) (by decide)
  have d4 (v : Bundle.Stage.gain P 5 = 2) :=
    rowInner t h (i:=4) (k:=5) (by decide) (by decide) (by decide) (y.2.2.1.mp v)
  have d5 (v : Bundle.Stage.gain P 6 = 2) :=
    rowInner t h (i:=5) (k:=6) (by decide) (by decide) (by decide) (z.2.2.1.mp v)
  have d6 := rowInner t h (i:=6) (k:=7) (by decide) (by decide) (by decide) f
  have := (Bundle.Stage.gainBound t (i:=4) (by decide)).2.1
  have := y.2.1
  have := z.2.1
  by_cases b5 : Bundle.Stage.gain P 5 = 2
  · have := d4 b5
    by_cases b6 : Bundle.Stage.gain P 6 = 2
    · have := d5 b6; omega
    omega
  have := d5 (by omega)
  omega

theorem fedDirectBound (p : Routes.Valid F) (s : Plan88 F)
    (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    8 + (direct F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 := by
  have := fedReadyBound p s f
  have := directRows p
  omega
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
