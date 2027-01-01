import ChargeRise
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Bipolar (distinctKeys)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {i j : Nat}

/-- Low pairs present at an input or at a required output. -/
def axes : List (Nib × Nib) :=
  Shear.twelveLabels.map (fun t => (t,0)) ++ Shear.twelveLabels.map (fun t => (0,t))

private theorem lowLive {g : Gate} (h : lowKey (val g) ≠ (0,0))
    (a : ¬ Triple.quiet g.1) (b : ¬ Triple.quiet g.2) : Triple.live g := by
  have d : Triple.act (val g) := by
    apply bne_iff_ne.mpr
    unfold lowKey nib at h
    simp only [Ne,Prod.mk.injEq] at h
    unfold stripe
    bv_decide
  simp [Triple.live,Triple.feed,a,b,d]

private theorem quietLow {x : Mask} (h : Triple.quiet x) : lowKey x = (0,0) ∧ nib 7 x = 0 := by
  obtain ⟨u,v⟩ := Prod.mk.inj ((quietView (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)).mp h)
  unfold lowKey
  unfold Triple.face at u
  simp only [Prod.mk.injEq]
  bv_decide

private theorem injLive (h : inject7 g) : Triple.live g := by
  obtain ⟨v,q⟩ := of_decide_eq_true h
  have u : lowKey g.1 ≠ (0,0) ∨ lowKey g.2 ≠ (0,0) := by
    unfold lowKey at v ⊢
    rw [val,nibXor,nibXor] at v
    simp only [Ne,Prod.mk.injEq] at v ⊢
    bv_decide
  apply lowLive v
  · intro t
    obtain ⟨z,w⟩ := quietLow t
    rcases q with a|b
    · exact a.2 w
    exact (u.resolve_left (fun k => k z)) b.1
  intro t
  obtain ⟨z,w⟩ := quietLow t
  rcases q with a|b
  · exact (u.resolve_right (fun k => k z)) a.1
  exact b.2 w

private def freshLow (g : Gate) := Triple.live g && !inject7 g
private def supply (F : List Gate) :=
  (inputs.filter Triple.act).map lowKey ++ (F.filter freshLow).map fun g => lowKey (val g)

private theorem supplyLength (F : List Gate) :
    (supply F).length + (F.filter inject7).length = 8 + (F.filter Triple.live).length := by
  have part : (F.filter freshLow).length + (F.filter inject7).length =
      (F.filter Triple.live).length := by
    induction F with
    | nil => rfl
    | cons g F ih =>
      have z : inject7 g → Triple.live g := injLive
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      unfold freshLow at *
      grind only [List.length_cons]
  rw [supply,List.length_append,List.length_map,List.length_map,
    show (inputs.filter Triple.act).length = 8 by native_decide]
  omega

private theorem supplyCover (p : Valid F) {x : Mask} (w : x ∈ wires F) (a : lowKey x ≠ (0,0)) :
    lowKey x ∈ supply F := by
  revert a
  apply ancestors (P:=fun z => lowKey z ≠ (0,0) → lowKey z ∈ supply F) p.ok.1 _ _ w
  · intro y m _ u
    have tab : inputs.all fun v => decide (lowKey v ≠ (0,0) → Triple.act v) := by native_decide
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨m,of_decide_eq_true (List.all_eq_true.mp tab _ m) u⟩))
  intro g mg l r u
  by_cases b : lowKey g.1 = (0,0)
  · have h : lowKey (val g) = lowKey g.2 := by
      unfold lowKey at b ⊢
      rw [val,nibXor,nibXor,(Prod.mk.inj b).1,(Prod.mk.inj b).2]
      simp
    rw [h]
    exact r (h ▸ u)
  by_cases c : lowKey g.2 = (0,0)
  · have h : lowKey (val g) = lowKey g.1 := by
      unfold lowKey at c ⊢
      rw [val,nibXor,nibXor,(Prod.mk.inj c).1,(Prod.mk.inj c).2]
      simp
    rw [h]
    exact l (h ▸ u)
  have live := lowLive u (fun h => b (quietLow h).1) (fun h => c (quietLow h).1)
  have h : freshLow g := by
    have no : ¬inject7 g := fun h => (of_decide_eq_true h).2.elim (fun j => b j.1) (fun j => c j.1)
    simp [freshLow,live,no]
  exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,h⟩))

/-- The eight inputs and the live gates must fund 24 distinct pure labels,
    all of the remaining low labels and every stripe 7 injection. -/
theorem lowResource (p : Valid F) :
    ∃ L : List (Nib × Nib), L.Nodup ∧
      (∀ x ∈ wires F, lowKey x ≠ (0,0) → lowKey x ∉ axes → lowKey x ∈ L) ∧
      L.length + (F.filter inject7).length + 16 ≤ (F.filter Triple.live).length := by
  let B := supply F
  have incl : axes ⊆ B := by
    have tab : axes ⊆ ((inputs ++ outputs).filter fun x => lowKey x != (0,0)).map lowKey := by
      native_decide
    intro t m
    obtain ⟨x,w,rfl⟩ := List.mem_map.mp (tab m)
    obtain ⟨v,q⟩ := List.mem_filter.mp w
    exact supplyCover p ((List.mem_append.mp v).elim (fun j => List.mem_append_right _ j)
      (p.ok.2 _)) (bne_iff_ne.mp q)
  have used : 24 ≤ (B.filter axes.contains).length := by
    rw [← show axes.length = 24 by native_decide]
    exact subLen (by native_decide) fun x h => List.mem_filter.mpr ⟨incl h,List.contains_iff_mem.mpr h⟩
  let U := B.filter fun u => !axes.contains u
  refine ⟨distinctKeys id U,MC.Bipolar.nodup _ _,?_,?_⟩
  · intro x m a n
    exact MC.Bipolar.mem id (show lowKey x ∈ U from List.mem_filter.mpr ⟨supplyCover p m a,by simp [n]⟩)
  have t : (B.filter axes.contains).length + U.length = B.length := by
    simpa only [List.length_append] using (List.filter_append_perm axes.contains B).length_eq
  have q := supplyLength F
  have := MC.Bipolar.length id U
  change B.length + _ = _ at q
  omega

private def mixedKey (v : Nib × Nib) := v.1 != 0 && v.2 != 0

private theorem mixedKeys (_p : Valid F) {U : List (Nib × Nib)}
    (h : ∀ x ∈ wires F, lowKey x ≠ (0,0) → lowKey x ∉ axes → lowKey x ∈ U) :
    (M F 0 3).map (fun g => lowKey (val g)) ⊆ U.filter mixedKey := by
  intro t w
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp w
  obtain ⟨v,u⟩ := List.mem_filter.mp m
  obtain ⟨k,a⟩ := Bool.and_eq_true_iff.mp u
  have d := (Bool.and_eq_true_iff.mp k).2
  have b : mixedKey (lowKey (val g)) := Bool.and_eq_true_iff.mpr ⟨d,a⟩
  have no : ∀ t ∈ axes, ¬mixedKey t := by native_decide
  have nz : lowKey (val g) ≠ (0,0) := fun z => bne_iff_ne.mp d (Prod.mk.inj z).1
  exact List.mem_filter.mpr ⟨h _ (tailVal (List.mem_map_of_mem v)) nz (fun z => no _ z b),b⟩

/-- Every 27-live program has at most eight distinct mixed low pairs. -/
theorem atMostEight (p : Valid F) (n : (F.filter Triple.live).length ≤ 27) :
    ∃ L : List (Nib × Nib), L.Nodup ∧
      (M F 0 3).map (fun g => lowKey (val g)) ⊆ L ∧ L.length ≤ 8 := by
  obtain ⟨U,d,h,l⟩ := lowResource p
  have := threeInject p
  exact ⟨_,d.filter _,mixedKeys p h,Nat.le_trans (List.length_filter_le _ _) (by omega)⟩

private theorem preciselyEven (p : Valid F) (a : (F.filter inject7).length ≤ 3) :
    Exterior.evenActive F := by
  intro z w t
  have d : lowKey z ≠ (0,0) := by
    unfold lowKey nib
    unfold Triple.act stripe at t
    simp only [Ne, Prod.mk.injEq]
    bv_decide
  apply Classical.byContradiction
  intro odd
  have h : Shear.parity (nib 7 z) = true := by change ¬Shear.parity (nib 7 z) = false at odd; simpa using odd
  have nd : (nibSums [nib 7 z,3,6,12]).Nodup := (show ∀ k : Nib, Shear.parity k →
    (nibSums [k,3,6,12]).Nodup by native_decide) _ h
  have inc : [nib 7 z,3,6,12] ⊆ nibSums (shifts7 F) :=
    List.cons_subset.mpr ⟨injectedSpan p w d,shiftedRank p⟩
  have q := subLen nd (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),shifts7,List.length_map] at q
  change 4 ≤ _ at q
  omega

/-- At 27 live gates, two mixed helpers force the entire budget of eight
    free low pairs onto mixed values. Every pure low pair is then standard. -/
theorem exactEight (p : Valid F) (n : (F.filter Triple.live).length ≤ 27)
    (m : 2 ≤ (M F 0 3).length) :
    (F.filter Triple.live).length = 27 ∧ (F.filter inject7).length = 3 ∧
    Exterior.evenActive F ∧
    (∀ x ∈ wires F, lowKey x ≠ (0,0) → (nib 0 x = 0 ∨ nib 3 x = 0) → lowKey x ∈ axes) ∧
    ∃ L : List (Nib × Nib), L.Nodup ∧
      (M F 0 3).map (fun g => lowKey (val g)) ⊆ L ∧ L.length = 8 ∧
      ∀ v ∈ L, v.1 ≠ 0 ∧ v.2 ≠ 0 := by
  obtain ⟨U,d,h,l⟩ := lowResource p
  have := threeInject p
  have a := mixedKeys p h
  have b := Exterior.eightMixed p n m a
  have c := List.length_filter_le mixedKey U
  refine ⟨by omega,by omega,preciselyEven p (by omega),?_,_,d.filter _,a,by omega,?_⟩
  · intro x w v r
    apply Classical.byContradiction
    intro no
    have nz : ¬mixedKey (lowKey x) := by
      intro j
      obtain ⟨j,k⟩ := Bool.and_eq_true_iff.mp j
      exact r.elim (bne_iff_ne.mp j) (bne_iff_ne.mp k)
    have t : (U.filter mixedKey).length < U.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨_,h x w v no,nz⟩
    omega
  intro v w
  simpa [mixedKey] using (List.mem_filter.mp w).2

#print axioms exactEight
end
end MC.Cut.Strip.Fold.Triad.TwoGap
