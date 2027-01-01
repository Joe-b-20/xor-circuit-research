import OneHeight
import OneMixedPrice

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act quiet face)
open MC.Side.OneHeight (low alphabet blocked permitted reached starts_sub)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {i j : Nat} {a e : Nib}

private theorem atZero (s : Triple.Pair i j)
    (off : ∀ x ∈ wires F, act x = false → odd x = false → nib 7 x = 0 ∨ nib 7 x = e)
    (H : List MC.Side.Val) (a : Nib) (w : x ∈ wires F)
    (v : nib i x = 0) (z : nib j x = 0) (o : odd x = false) :
    face i x ∈ reached H a e := by
  have h : act x = false := by
    simp only [act,stripe,bne_eq_false_iff_eq]
    unfold nib at v z
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  apply starts_sub H a e
  rw [face,v]
  rcases off x w h o with r|r
  · rw [r];exact List.mem_cons_self
  rw [r]
  simp [MC.Side.OneHeight.starts]

/-- Even if every height change at the common mixed low label is free,
    one even inactive offset cannot suffice with five pure helpers. -/
theorem fixedLowSix (p : Valid F) (s : Triple.Pair i j)
    (off : ∀ x ∈ wires F, act x = false → odd x = false → nib 7 x = 0 ∨ nib 7 x = e)
    (same : ∀ x ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 → nib i x = a) :
    6 ≤ (P F i j).length := by
  apply Nat.le_of_not_gt
  intro small
  have tri : ∀ g ∈ F, nib i (val g) ≠ 0 → nib i g.1 ≠ 0 → nib i g.2 ≠ 0 →
      nib j (val g) = 0 ∧ nib j g.1 = 0 ∧ nib j g.2 = 0 := by
    intro g m u v w
    obtain ⟨b,c⟩ := Flow.parents p m
    have q : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
    have t := same _ q u
    have l := same _ b v
    have r := same _ c w
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    bv_decide
  have rev : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨H,m,perm⟩ := MC.Side.Optimal.optimal (by omega) (triangleReach p rev tri)
  have seen (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0) :
      face i x ∈ alphabet H := by
    have h := pureSet p s u z
    rcases List.mem_append.mp h with r|r
    · rcases List.mem_append.mp r with b|t
      · have tab : ∀ t ∈ MC.Side.base, low t ≠ 0 → t ∈ ([1,2,4,8] : List MC.Side.Val) :=
          by native_decide
        have d : low (face i x) ≠ 0 := by unfold low face;bv_decide
        exact List.mem_append_left _ (List.mem_append_left _ (tab _ b d))
      exact List.mem_append_left _ (List.mem_append_right _ t)
    exact List.mem_append_right _ (perm.mem_iff.mp r)
  obtain ⟨even,cert⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp MC.Side.OneHeight.checked H m)
  have par (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0) :
      odd x = false := by
    have k := List.all_eq_true.mp even _ (seen x u v z)
    unfold face at k
    unfold odd parity
    bv_decide
  let A := reached H a e
  obtain ⟨bad,closed⟩ := Bool.and_eq_true_iff.mp (of_decide_eq_true cert a e)
  have allowedMove (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0)
      (w : permitted a A (face i x)) : face i x ∈ A := by
    have t := List.all_eq_true.mp closed _ (seen x u v z)
    exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp t).resolve_right
      (fun h => by change (!permitted a A (face i x)) = true at h;rw [w] at h;contradiction))
  have reach (x : Mask) (u : x ∈ wires F) :
      nib j x = 0 → odd x = false → face i x ∈ A := by
    apply ancestors (P:=fun y => nib j y = 0 → odd y = false → face i y ∈ A) p.ok.1 _ _ u
    · intro y w _ _ o
      have tab : inputs.all (fun x => decide (odd x = false → face i x ∈ ([0,1,2,4,8] : List MC.Side.Val))) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
      apply starts_sub H a e
      have d := of_decide_eq_true (List.all_eq_true.mp tab _ w) o
      simp [MC.Side.OneHeight.starts]
      simp at d;grind
    intro g w l r z o
    have q : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem w)
    by_cases v : nib i (val g) = 0
    · exact atZero s off H a q v z o
    apply allowedMove _ q v z
    apply Bool.or_eq_true_iff.mpr
    by_cases t : nib i (val g) = a
    · left;apply beq_iff_eq.mpr;unfold low face;bv_decide
    right
    obtain ⟨b,c⟩ := Flow.parents p w
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have sl := same _ b
    have sr := same _ c
    have zl : nib j g.1 = 0 := by bv_decide
    have zr : nib j g.2 = 0 := by bv_decide
    have eq : odd g.1 = odd g.2 := by
      unfold odd parity nib val at o
      unfold odd parity nib
      bv_decide
    have ol : odd g.1 = false := by
      by_cases a : nib i g.1 = 0
      · exact eq.trans (par _ c (by bv_decide) zr)
      exact par _ b a zl
    apply List.any_eq_true.mpr
    refine ⟨_,l zl ol,List.contains_iff_mem.mpr ?_⟩
    rw [Triple.faceVal,show face i g.1 ^^^ face i g.2 ^^^ face i g.1 = face i g.2 by unfold face;bv_decide]
    exact r zr (eq.symm.trans ol)
  have sub : MC.Side.targets ⊆ A := by
    have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0 && !odd x)).map (face i) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    intro t w
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp (need w)
    obtain ⟨v,k⟩ := List.mem_filter.mp u
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp k
    exact reach _ (p.ok.2 _ v) (beq_iff_eq.mp b) (by simpa using c)
  have yes : MC.Side.targets.all A.contains := List.all_eq_true.mpr
    (fun _ w => List.contains_iff_mem.mpr (sub w))
  change (!MC.Side.targets.all A.contains) = true at bad
  rw [yes] at bad;contradiction

/-- When both mixed low coordinates are fixed, the pure helpers already
    use all twelve slots. No mixed wire can then occur. -/
theorem fixedLowNoMix (p : Valid F) (cap : (F.filter Triple.helper).length ≤ 12)
    (off : ∀ x ∈ wires F, act x = false → odd x = false → nib 7 x = 0 ∨ nib 7 x = e)
    (same : ∀ x ∈ wires F, nib 0 x ≠ 0 → nib 3 x ≠ 0 →
      ∀ y ∈ wires F, nib 0 y ≠ 0 → nib 3 y ≠ 0 → nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y) :
    ∀ x ∈ wires F, nib 0 x ≠ 0 → nib 3 x = 0 := by
  intro x m u
  apply Classical.byContradiction
  intro v
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have a := fixedLowSix (a:=nib 0 x) p s off (fun y h b c => (same y h b c x m u v).1)
  have b := fixedLowSix (a:=nib 3 x) p t off (fun y h b c => (same y h c b x m u v).2)
  obtain ⟨_,h,_⟩ := fullMixed p s m u v
  have := List.length_pos_of_mem h
  have := pureSize F s
  omega

#print axioms fixedLowSix
#print axioms fixedLowNoMix
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
