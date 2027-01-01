import LowSeven

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act)
open TwoGap.Shear (odd move Conflict)
open TwoGap (lowKey M)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}
private def crossBoth (x : Mask) := nib 0 x != 0 && nib 3 x != 0

private theorem mixed_eq (L : List Gate) :
    ((L.filter charged).map val).filter crossBoth = (M L 0 3).map val := by
  rw [List.filter_map,List.filter_filter]
  have eq : (fun g => (crossBoth ∘ val) g && charged g) =
      fun g => Triple.helper g && nib 0 (val g) != 0 && nib 3 (val g) != 0 := by
    funext g
    by_cases a : nib 0 (val g) = 0
    · simp [a,crossBoth]
    by_cases b : nib 3 (val g) = 0
    · simp [b,crossBoth]
    have u : Triple.act (val g) := by
      simp only [Triple.act,bne_iff_ne,stripe]
      unfold nib at a
      bv_decide
    have a0 : (nib 0 (val g) == 0) = false := beq_eq_false_iff_ne.mpr a
    have b0 : (nib 3 (val g) == 0) = false := beq_eq_false_iff_ne.mpr b
    have a1 : (nib 0 (val g) != 0) = true := bne_iff_ne.mpr a
    have b1 : (nib 3 (val g) != 0) = true := bne_iff_ne.mpr b
    have z : Triple.terminal g = false := by simp only [Triple.terminal,a0,b0,Bool.false_and,Bool.false_or,Bool.and_false]
    simp only [Function.comp_apply,Triple.helper,charged,Seventh.incoming,Triple.live,Triple.feed,crossBoth,a1,b1,u,z,Triple.quiet,Bool.not_true,Bool.not_false,Bool.false_and,Bool.true_and,Bool.and_true]
  rw [eq]

private theorem mixedProjected (ok : Computes F) (m : x ∈ wires F) (c : crossBoth x) :
    key x ∈ ((M F 0 3).map val).map key := by
  have a : act x := by
    unfold crossBoth nib at c
    unfold act stripe
    bv_decide
  obtain ⟨y,t,h⟩ := List.mem_map.mp (rootOfVisible ok m (by simp [Triple.quiet,a]))
  have ay : crossBoth y := by
    unfold key stripe at h
    unfold crossBoth nib at c ⊢
    bv_decide
  rw [←mixed_eq]
  rcases List.mem_append.mp t with l|l
  · exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨l,ay⟩,h⟩
  have d : inputs.all (fun v => !crossBoth v) := by native_decide
  have := List.all_eq_true.mp d _ (List.mem_filter.mp l).1
  simp [ay] at this

private theorem mixedMoved (ok : Computes G) (he : Triple.high e = e)
    (kept : ∀ v ∈ wires F, act v → move e (key v) ∈ wires G)
    (m : x ∈ ((M F 0 3).map val).map key) : move e x ∈ ((M G 0 3).map val).map key := by
  obtain ⟨_,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,l,rfl⟩ := List.mem_map.mp k
  obtain ⟨n,a⟩ := List.mem_filter.mp l
  simp only [Bool.and_eq_true] at a
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a.1.1).1).1
  have j : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem n)
  have c : crossBoth (val g) := Bool.and_eq_true_iff.mpr ⟨a.1.2,a.2⟩
  have d : crossBoth (move e (key (val g))) := by
    unfold Triple.high stripe at he
    unfold crossBoth nib at c
    unfold crossBoth nib move key stripe
    bv_decide
  have z : key (move e (key (val g))) = move e (key (val g)) := by
    unfold Triple.high stripe at he
    unfold key move stripe
    bv_decide
  exact z ▸ mixedProjected ok (kept _ j b) d

private theorem conflictAt (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (he : Triple.high e = e) (o : odd e) :
    ∃ x y, Conflict F x y ∧ Triple.high (x ^^^ y) = e := by
  obtain ⟨x,y,a,b⟩ := oddConflicts ok cap o
  refine ⟨_,_,a,?_⟩
  unfold nib at b
  unfold Triple.high stripe at he ⊢
  bv_decide

private theorem moveChoice (h : x ≠ y) :
    ∃ e, Triple.high e = e ∧ odd e ∧ move e x ≠ move e y := by
  by_cases q : move (MC.unit 7) x = move (MC.unit 7) y
  · refine ⟨MC.unit 15,by native_decide,by native_decide,?_⟩
    unfold move MC.unit at q ⊢
    bv_decide
  exact ⟨MC.unit 7,by native_decide,by native_decide,q⟩

/-- Preserve at least two mixed projections while lowering the live bill
    by one. Only seven distinct mixed low pairs can occur in the witness. -/
theorem shearSeven (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length ≤ 27 ∧ 2 ≤ (M G 0 3).length ∧
      ∃ U : List (Nib × Nib), (M G 0 3).map (fun g => lowKey (val g)) ⊆ U ∧ U.length ≤ 7 := by
  rcases overSparse ok with h|⟨_,_,x,m,y,n,k⟩
  · omega
  obtain ⟨e,he,o,ne⟩ := moveChoice k
  obtain ⟨a,b,c,r⟩ := conflictAt ok cap he o
  obtain ⟨G,v,j,keep,back⟩ := compactShear ok cap c r
  have p := mixedMoved v.ok he keep m
  have q := mixedMoved v.ok he keep n
  have two : 2 ≤ (((M G 0 3).map val).map key).length := by
    apply subLen (xs:=[move e x,move e y]) (by simp [ne])
    intro t mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl|rfl
    · exact p
    exact q
  rw [List.length_map,List.length_map] at two
  obtain ⟨U,s,l⟩ := mixedLowSeven ok cap
  refine ⟨G,v,j,two,U,?_,l⟩
  intro u h
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp h
  obtain ⟨z,mz,_,eq⟩ := back g mg
  have t : lowKey (val g) = lowKey z := by
    unfold Triple.high stripe at he
    rw [eq]
    unfold lowKey nib move key stripe
    apply Prod.ext <;> simp only <;> bv_decide
  have b : crossBoth z := by
    have f := (List.mem_filter.mp mg).2
    simp only [Bool.and_eq_true] at f
    have d : crossBoth (val g) := Bool.and_eq_true_iff.mpr ⟨f.1.2,f.2⟩
    unfold lowKey at t
    simp only [Prod.mk.injEq] at t
    simpa only [crossBoth,t.1,t.2] using d
  obtain ⟨_,ml,hz⟩ := List.mem_map.mp (mixedProjected ok mz b)
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ml
  apply s
  refine List.mem_map.mpr ⟨a,ma,?_⟩
  rw [t]
  unfold key stripe at hz
  unfold lowKey nib
  apply Prod.ext <;> simp only <;> bv_decide

end
end MC.Cut.Strip.Fold.Triad.Exterior
