import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section
variable {F : List Gate} {x : Mask}

theorem tracePassive (p : Valid F) (cl : ¬crosses F (block 7))
    (m : x ∈ wires F) (a : path F 7 x) (n : nib 7 x ≠ 0) : ¬Triple.act x := by
  by_cases s : x ∈ stage F
  · have t := (stageInfo p.fr).2.2.1 _ s 7 (by decide) n
    unfold localTo stripe at t
    unfold Triple.act stripe
    bv_decide
  have k := Lens.withinBlock p (by decide : 7 ∈ positions) cl m s (decide_eq_true (.inl a))
  have z : Lens.window 7 &&& (stripe 0 ||| stripe 3) = 0 := by decide
  unfold seeAt at k
  unfold Triple.act
  bv_decide

theorem highTraceGates (p : Valid F) (cl : ¬crosses F (block 7))
    (P : Nib → Prop) (unit : ∀ z ∈ ([0,1,2,4,8] : List Nib), P z)
    (step : ∀ g ∈ F, Seventh.highOnly g → path F 7 (val g) →
      ¬Triple.act g.1 → ¬Triple.act g.2 → ¬Triple.act (val g) →
      nib 7 g.1 ≠ 0 → nib 7 g.2 ≠ 0 → nib 7 (val g) ≠ 0 →
      P (nib 7 g.1) → P (nib 7 g.2) → P (nib 7 (val g))) :
    ∀ z ∈ ([14,13,11,7] : List Nib), P z := by
  intro z hz
  have tab : ([14,13,11,7] : List Nib) ⊆ (primary (col 7)).map (nib 7) := by native_decide
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp (tab hz)
  suffices h : path F 7 x → P (nib 7 x) from h ⟨x,m,.here⟩
  apply ancestors (P:=fun y => path F 7 y → P (nib 7 y)) p.ok.1 _ _
    (p.ok.2 _ (RankEdit.over 7 (by decide) m))
  · intro y h _ _
    have t : inputs.map (nib 7) ⊆ ([0,1,2,4,8] : List Nib) := by native_decide
    exact unit _ (t (List.mem_map_of_mem h))
  intro g mg left right a
  obtain ⟨u,v⟩ := Flow.parents p mg
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem mg)
  have l := pathParent mg (.inl rfl) a
  have r := pathParent mg (.inr rfl) a
  have e : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
  by_cases n : nib 7 (val g) = 0
  · rw [n];exact unit _ List.mem_cons_self
  by_cases b : nib 7 g.1 = 0
  · rw [show nib 7 (val g) = nib 7 g.2 by bv_decide];exact right r
  by_cases c : nib 7 g.2 = 0
  · rw [show nib 7 (val g) = nib 7 g.1 by bv_decide];exact left l
  have off := tracePassive p cl w a n
  have lit (y : Mask) (h : nib 7 y ≠ 0) : Seventh.shape.lit y := by
    rw [Seventh.litQuiet]
    unfold nib at h
    have z : Triple.high y ≠ 0 := by unfold Triple.high stripe;bv_decide
    simp [Triple.quiet]
    exact .inr z
  have h : Seventh.highOnly g := by
    simp [Seventh.highOnly,Code.mix,lit _ b,lit _ c,lit _ n,off]
  exact step g mg h a (tracePassive p cl u l b) (tracePassive p cl v r c) off b c n (left l) (right r)

theorem highTrace (p : Valid F) (cl : Clean F [7])
    (P : Nib → Prop) (unit : ∀ z ∈ ([0,1,2,4,8] : List Nib), P z)
    (step : ∀ x ∈ wires F, ¬Triple.act x → ∀ a b : Nib,
      P a → P b → nib 7 x = a ^^^ b → P (nib 7 x)) :
    ∀ z ∈ ([14,13,11,7] : List Nib), P z := by
  apply highTraceGates p (cl 7 (by decide)) P unit
  intro g m _ _ _ _ off _ _ _ a b
  exact step _ (tailVal (List.mem_map_of_mem m)) off _ _ a b (nibXor _ _ _)

#print axioms highTrace
end
end MC.Cut.Strip.Fold.Triad.Exterior
