import ResetBase
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act ext)
open Physical TwoHoles
noncomputable section

theorem resetFees (F : List Gate) :
    (F.filter extEntry).length + (F.filter richGate).length +
      (((F.filter reset).map val).filter act).length +
      (((F.filter reset).map val).filter richRoot).length ≤ TwoHoles.fees F := by
  unfold TwoHoles.fees
  induction F with
  | nil => simp
  | cons g t ih =>
    have k : ¬quiet (val g) → ¬act (val g) → Triple.high (val g) ≠ 0 := by
      intro a b c
      exact a (by simp [Triple.quiet,b,c])
    have d : extEntry g → incoming g ∧ ¬richGate g ∧ ¬reset g := by
      intro p
      obtain ⟨⟨j,_⟩,n⟩ := Bool.and_eq_true_iff.mp (show extEntry g from p) |>.imp_left Bool.and_eq_true_iff.mp
      exact ⟨j,by simp [richGate,charged,j],fun s => bne_iff_ne.mp n (resetDry s)⟩
    have h : extEntry g ∨ richGate g → Triple.feed g || Triple.stray g := by
      simp only [extEntry,richGate,richRoot,charged,incoming,Triple.stray,Triple.feed,
        Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]
      rintro (⟨⟨⟨a,b⟩,_⟩,e⟩|⟨⟨a,_⟩,f,e⟩)
      · by_cases u : act (val g)
        · exact .inl ⟨u,b⟩
        exact .inr ⟨⟨Bool.eq_false_iff.mpr u,e⟩,k (by simp [a]) u⟩
      exact .inr ⟨⟨f,e⟩,k (by simp [a]) (by simp [f])⟩
    have w : reset g → ¬richGate g ∧ ¬richRoot (val g) ∧ (act (val g) → Triple.feed g) := by
      intro u
      have v := resetDry u
      have o := (Bool.and_eq_true_iff.mp (resetIncoming u)).2
      refine ⟨fun e => ?_,fun e => ?_,fun a => Bool.and_eq_true_iff.mpr ⟨a,o⟩⟩
      · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).2).2 v
      exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp e).2 v
    simp only [List.filter_cons]
    by_cases z : reset g
    · simp only [z,if_true,List.map_cons,List.filter_cons]
      grind only [List.length_cons]
    simp only [if_neg z]
    grind only [List.length_cons]

/-- Allowing arbitrary extension resets does not remove the price
of a repeated root. The paid count now only includes entries that
can actually pass a nonzero signal to a nonzero result. -/
theorem resetBudget (p : Valid F) (cl : Clean F [5,6,7]) :
    62 + excess (collapse (resetRoots F)) + TwoHoles.full F + (F.filter extEntry).length ≤ F.length := by
  have b := arbitraryClean p cl
  have u := resetFees F
  have w := liftedCost p ((F.filter reset).map val)
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold LastPressure.pressure at b
  unfold TwoHoles.fees at u
  unfold TwoHoles.full resetRoots
  omega

theorem resetBound (p : Valid F) (cl : Clean F [5,6,7]) (ex : 0 < (exits2 F).length) :
    74 + excess (collapse (resetRoots F)) + TwoHoles.full F ≤ F.length := by
  have := resetBudget p cl
  have := twelve124 p ex
  omega

theorem cap76 (p : Valid F) (cl : Clean F [5,6,7]) (l : F.length ≤ 76) :
    excess (collapse (resetRoots F)) + TwoHoles.full F +
      ((F.filter extEntry).length - 12) ≤ 2 ∧
    excess (collapse (base F)) + TwoHoles.full F +
      ((F.filter extEntry).length - 12) ≤ 2 ∧
    12 ≤ (F.filter extEntry).length := by
  have ex : 0 < (exits2 F).length := by have := (exitPressure76 p l cl).1;omega
  have b := resetBudget p cl
  have r := twelve124 p ex
  refine ⟨by omega,?_,r⟩
  have j := arbitraryClean p cl
  have u := fees124 F
  have w := collapseCost p
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold LastPressure.pressure at j
  unfold TwoHoles.fees at u
  unfold TwoHoles.full
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
