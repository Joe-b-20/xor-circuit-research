import LastBound
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

theorem leftUnder (p : Valid F) (m : x ∈ wires F) (q : quiet x) (c : Clean F [5,6,7])
    (e : spareCount F [5,6,7] 2 = 0) (n : x ∉ primary (col 2))
    (i : Nat) (k : i = 1 ∨ i = 2) (a : x &&& stripe i ≠ 0) :
    x ∈ stage F ∧ x &&& stripe i = x := by
  by_cases u : x ∈ stage F
  · exact ⟨u,Six.localPure p u i (by rcases k with rfl|rfl <;> decide) a⟩
  have z : x ∉ inputs := fun w => u ((stageInfo p.fr).1 w)
  obtain ⟨g,t,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right z)
  have w : ¬spareGate F [5,6,7] 2 g := by
    intro b
    exact (Nat.ne_of_gt (List.length_pos_of_mem (List.mem_filter.mpr ⟨t,b⟩))) e
  have h : Taken F [5,6,7] g := by
    apply Classical.byContradiction;intro d
    apply w;apply decide_eq_true
    simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
    simp [stray,q.1,q.2,d,n]
  obtain ⟨j,uj,v⟩ := h.resolve_left u
  have z := Physical.inside p (by decide) c t uj v
  have off : Lens.window j &&& stripe i = 0 := by
    simp at uj;rcases uj with rfl|rfl|rfl <;> rcases k with rfl|rfl <;> decide
  unfold seeAt at z
  exact (a (by bv_decide)).elim

theorem leftDiff (p : Valid F) (m : x ∈ wires F) (q : quiet x) (c : Clean F [5,6,7])
    (e : spareCount F [5,6,7] 2 = 0) (a : x ^^^ y ∈ primary (col 2))
    (n : x ≠ 0) (hy : y ∈ primary (col 2)) : False := by
  have tab : (primary (col 2)).all fun u => (primary (col 2)).all fun v => decide (v ≠ u →
      v ^^^ u ∉ primary (col 2) ∧ (v ^^^ u) &&& stripe 1 ≠ 0 ∧
        (v ^^^ u) &&& stripe 1 ≠ v ^^^ u) := by native_decide
  obtain ⟨j,k,l⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab y hy) _ a) (by intro eq;exact n (by bv_decide))
  rw [show x ^^^ y ^^^ y = x by bv_decide] at j k l
  exact l (leftUnder p m q c e j _ (.inl rfl) k).2

theorem leftSplit (p : Valid F) (m : x ∈ wires F) (l : y ∈ wires F)
    (n : x ≠ 0) (k : y ≠ 0) (q : quiet x) (t : quiet y) (c : Clean F [5,6,7])
    (e : spareCount F [5,6,7] 2 = 0) (a : x ^^^ y ∈ primary (col 2))
    (u : x &&& stripe 1 ≠ 0) : (x ^^^ y) &&& stripe 1 ∈ stage F := by
  have f : x ∉ primary (col 2) := fun v => leftDiff p l t c e (by rw [BitVec.xor_comm];exact a) k v
  have d : y ∉ primary (col 2) := fun v => leftDiff p m q c e a n v
  obtain ⟨r,b⟩ := leftUnder p m q c e f _ (.inl rfl) u
  have off : stripe 1 &&& stripe 2 = 0 := by decide
  have z : (primary (col 2)).all (fun w => w &&& stripe 2 != 0) := by native_decide
  have z' := bne_iff_ne.mp (List.all_eq_true.mp z _ a)
  have w := (leftUnder p l t c e d _ (.inr rfl) (by bv_decide)).2
  rw [show (x ^^^ y) &&& stripe 1 = x by bv_decide];exact r
end
end MC.Cut.Strip.Fold.Triad.TwoGap
