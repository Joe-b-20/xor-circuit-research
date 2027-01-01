import CrossingCertificate

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Bipolar

/-- Opposite-parity pairs at the same key must fit the square budget for excess. -/
theorem keyedCap {α β : Type} [DecidableEq β] (M : List α) (key : α → β) (h : α → Nib) :
    ∃ L : List Nib, 4 * L.length ≤ (M.length - (distinctKeys key M).length + 1)^2 ∧
    ∀ x ∈ M, ∀ y ∈ M, key x = key y → parity (h x ^^^ h y) → h x ^^^ h y ∈ L := by
  let c := fun a => parity (h a)
  let v := fun a : α × α => h a.1 ^^^ h a.2
  refine ⟨(pairs c key M).map v, by rw [List.length_map]; exact bound c key M, ?_⟩
  intro x m y n e p
  have d : c x ≠ c y := by
    unfold c
    unfold parity at p ⊢
    bv_decide
  rcases MC.Bipolar.cover c key m n e d with t|t
  · exact List.mem_map.mpr ⟨_,t,rfl⟩
  exact List.mem_map.mpr ⟨_,t,BitVec.xor_comm _ _⟩

theorem mixedCap (M : List (Nib × Nib × Nib)) :
    ∃ L : List Nib,
      4 * L.length ≤ (M.length - (distinctKeys (fun v => (v.1,v.2.1)) M).length + 1)^2 ∧
      ∀ x ∈ M, ∀ y ∈ M, x.1 = y.1 → x.2.1 = y.2.1 → parity (x.2.2 ^^^ y.2.2) →
        x.2.2 ^^^ y.2.2 ∈ L := by
  obtain ⟨L,b,p⟩ := keyedCap M (fun v => (v.1,v.2.1)) (fun v => v.2.2)
  exact ⟨L,b,fun x m y n i j => p x m y n (Prod.ext i j)⟩

theorem pureCap (L : List Nib) (size : L.length ≤ 1) : (crossDiff L).length ≤ L.length := by
  rcases L with _|⟨x,_|⟨y,T⟩⟩
  · decide
  · cases e : parity x <;> simp [crossDiff,e]
  simp at size

open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
variable {F : List Gate} {x y : Mask}

/-- A wire with both low nibbles nonzero must be supplied by a mixed helper. -/
theorem mixedSourceLow (p : Valid F) (mx : x ∈ wires F) (sx : act x)
    (a : nib 0 x ≠ 0) (b : nib 3 x ≠ 0) :
    ∃ g ∈ M F 0 3, bothLow g = (nib 0 x,nib 3 x) ∧ nib 7 (val g) = nib 7 x := by
  have ni : Exterior.key x ∉ inputs := by
    intro j
    have spec : inputs.all (fun t => nib 0 t == 0 || nib 3 t == 0) := by native_decide
    have s := List.all_eq_true.mp spec _ j
    rw [(keyNibs x).1,(keyNibs x).2.1] at s
    exact (Bool.or_eq_true_iff.mp s).elim (fun h => a (beq_iff_eq.mp h)) (fun h => b (beq_iff_eq.mp h))
  have nt : ¬goalTag x := by
    intro j
    rcases Bool.or_eq_true_iff.mp j with h|h
    · exact b (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
    exact a (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1)
  obtain ⟨g,m,d⟩ := sourceIf p mx sx ni nt
  have eq := keyNibs (val g)
  rw [d,(keyNibs x).1,(keyNibs x).2.1,(keyNibs x).2.2] at eq
  obtain ⟨s,t,u⟩ := eq
  obtain ⟨i,z⟩ := List.mem_filter.mp m
  refine ⟨g, List.mem_filter.mpr ⟨i,?_⟩,Prod.ext s.symm t.symm,u.symm⟩
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨z,bne_iff_ne.mpr (s ▸ a)⟩,bne_iff_ne.mpr (t ▸ b)⟩

theorem mixedSourcePair (p : Valid F) (mx : x ∈ wires F) (my : y ∈ wires F)
    (sx : act x) (sy : act y) (u : nib 0 x = nib 0 y) (v : nib 3 x = nib 3 y)
    (o : parity (nib 7 x ^^^ nib 7 y)) (a : nib 0 x ≠ 0) (b : nib 3 x ≠ 0) :
    ∃ g ∈ M F 0 3, ∃ h ∈ M F 0 3, g ≠ h ∧ bothLow g = (nib 0 x,nib 3 x) ∧
      bothLow h = (nib 0 x,nib 3 x) ∧ nib 7 (val g) = nib 7 x ∧ nib 7 (val h) = nib 7 y := by
  obtain ⟨g,mg,c,d⟩ := mixedSourceLow p mx sx a b
  obtain ⟨h,mh,e,f⟩ := mixedSourceLow p my sy (u ▸ a) (v ▸ b)
  rw [←u,←v] at e
  refine ⟨g,mg,h,mh,?_,c,e,d,f⟩
  intro z
  rw [←d,←f,z,BitVec.xor_self] at o
  contradiction

end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
