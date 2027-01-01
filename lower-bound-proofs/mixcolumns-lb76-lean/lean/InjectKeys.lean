import FreeReach
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- Every pair of nonzero low labels on a wire already occurs on a
    genuine mixed helper with two nonzero low inputs. The side and high
    coordinates of other wires need not be retained. -/
theorem lowSource (p : Valid F) (s : Triple.Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    ∃ g ∈ M F i j, nib i (val g) = nib i x ∧ nib j (val g) = nib j x ∧
      (nib i g.1 ≠ 0 ∨ nib j g.1 ≠ 0) ∧ (nib i g.2 ≠ 0 ∨ nib j g.2 ≠ 0) := by
  revert a b
  apply ancestors (P:=fun x => nib i x ≠ 0 → nib j x ≠ 0 →
    ∃ g ∈ M F i j, nib i (val g) = nib i x ∧ nib j (val g) = nib j x ∧
      (nib i g.1 ≠ 0 ∨ nib j g.1 ≠ 0) ∧ (nib i g.2 ≠ 0 ∨ nib j g.2 ≠ 0)) p.ok.1 _ _ m
  · intro y u _ a b
    have tab : inputs.all (fun v => decide (nib i v = 0 ∨ nib j v = 0)) := by
      rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> native_decide
    exact ((of_decide_eq_true (List.all_eq_true.mp tab y u)).elim a b).elim
  intro g mg l r u v
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  by_cases a : nib i g.1 ≠ 0 ∨ nib j g.1 ≠ 0
  case neg =>
    have h : nib i (val g) = nib i g.2 := by bv_decide
    have k : nib j (val g) = nib j g.2 := by bv_decide
    rw [h,k];exact r (h ▸ u) (k ▸ v)
  by_cases d : nib i g.2 ≠ 0 ∨ nib j g.2 ≠ 0
  case neg =>
    have h : nib i (val g) = nib i g.1 := by bv_decide
    have k : nib j (val g) = nib j g.1 := by bv_decide
    rw [h,k];exact l (h ▸ u) (k ▸ v)
  have c (y : Mask) (h : Triple.quiet y) : nib i y = 0 ∧ nib j y = 0 := by
    obtain ⟨k,t⟩ := Prod.mk.inj ((quietView s).mp h)
    exact ⟨by unfold face at k;bv_decide,t⟩
  have cl : ¬Triple.quiet g.1 := by intro h;have := c _ h;bv_decide
  have cr : ¬Triple.quiet g.2 := by intro h;have := c _ h;bv_decide
  have active : Triple.act (val g) := by
    apply bne_iff_ne.mpr
    have si : i = 0 ∨ i = 3 := s.imp And.left And.left
    rcases si with rfl|rfl <;> unfold nib at u <;> unfold stripe <;> bv_decide
  have non : ¬Triple.terminal g := by
    intro o
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp o).2
    have z : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
      tr.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
        (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact z.elim v u
    exact z.elim u v
  have w : Triple.helper g := by simp [Triple.helper,Triple.live,feed,active,cl,cr,non]
  exact ⟨g,List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨w,bne_iff_ne.mpr u⟩,bne_iff_ne.mpr v⟩⟩,rfl,rfl,a,d⟩

end
end MC.Cut.Strip.Fold.Triad.TwoGap
