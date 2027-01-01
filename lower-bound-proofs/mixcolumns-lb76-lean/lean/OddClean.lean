import CleanCounts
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
open TwoHoles Core.Trim
open Triple (act ext)
open Physical
noncomputable section

private theorem tooManyIfOdd (p : Valid F) (odd : ¬evenActive F) :
    ∃ V : Word, V.Nodup ∧ V ⊆ (base F).map key ∧ (∀ x ∈ V, act x) ∧ 35 ≤ V.length := by
  apply Classical.byContradiction
  intro no
  apply odd
  apply (active34 p ?_).2.2
  intro V n h a
  apply Nat.le_of_not_gt
  intro z
  exact no ⟨V,n,h,a,z⟩

private theorem feesTight (eq : (F.filter extEntry).length + (F.filter richGate).length =
    TwoHoles.fees F) (m : g ∈ F.filter incoming) (z : ext (edge g) = 0) :
    ¬act (val g) ∧ ext (val g) = 0 := by
  let u : Gate → Bool := fun g => incoming g && ext (edge g) == 0 &&
      (act (val g) || ext (val g) != 0)
  have ct (G : List Gate) : (G.filter extEntry).length + (G.filter richGate).length +
      (G.filter u).length ≤ TwoHoles.fees G := by
    unfold TwoHoles.fees
    induction G with
    | nil => simp
    | cons a G ih =>
      have price (x : Gate) : (!Triple.quiet (val x) && (act (val x) || ext (val x) != 0) &&
         (incoming x || !act (val x))) → (Triple.feed x || Triple.stray x) := by
        simp only [incoming,Triple.feed,Triple.stray,Triple.quiet,Bool.and_eq_true,Bool.or_eq_true,
          Bool.not_eq_true',Bool.and_eq_false_iff,Bool.not_eq_false',beq_eq_false_iff_ne]
        grind
      have s : extEntry a → incoming a ∧ ¬richGate a ∧ ¬u a := by
        simp only [extEntry,richGate,charged,u,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq]
        grind
      have t : richGate a → ¬u a := by simp only [richGate,charged,u,Bool.and_eq_true];grind
      have pay : extEntry a ∨ richGate a ∨ u a → (Triple.feed a || Triple.stray a) := by
        apply fun hs => price a ?_
        simp only [extEntry,u,richGate,richRoot,charged,incoming,Bool.and_eq_true,Bool.or_eq_true] at hs ⊢
        grind
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have ne : ¬u g := by
    intro t
    have k := List.length_pos_of_mem (List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,t⟩)
    have := ct F
    omega
  have i := (List.mem_filter.mp m).2
  simp only [u,i,z,beq_self_eq_true,Bool.true_and,Bool.or_eq_true,bne_iff_ne] at ne
  exact ⟨fun h => ne (.inl h),Classical.byContradiction (fun h => ne (.inr h))⟩

structure OddClean76 (F : List Gate) : Prop where
  activeKeys : ∃ V : Word, V.Nodup ∧ V.length = 35 ∧ V ⊆ (base F).map key ∧
    (∀ y ∈ V, act y) ∧ (∀ x ∈ wires F, act x → key x ∈ V)
  pressure : LastPressure.pressure F = 40
  fees : TwoHoles.fees F = 12 + (F.filter richGate).length
  live : (F.filter Triple.live).length + (F.filter richGate).length = 28
  rich : (F.filter richGate).length ≤ 1
  noExt : ∀ g ∈ F.filter incoming, ext (edge g) = 0 → ¬act (val g) ∧ ext (val g) = 0

theorem oddClean76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7])
    (odd : ¬evenActive F) : OddClean76 F := by
  obtain ⟨e,_,_,x,t,_,h⟩ := (clean76 p l cl).slack odd
  obtain ⟨V,n,k,a,v⟩ := tooManyIfOdd p odd
  have s (W : Word) (nd : W.Nodup) (sub : W ⊆ (base F).map key)
      (actw : ∀ x ∈ W, act x) : W.length ≤ 35 := by
    have := allList p cl nd sub actw
    unfold effective at e
    omega
  have size := s V n k a
  have live := liftedList [] n k a
  simp only [List.nil_append,List.filter_nil,List.length_nil,Nat.add_zero] at live
  have fee := fees124 F
  have b := arbitraryClean p cl
  change (F.filter Triple.live).length + TwoHoles.fees F + _ + _ + _ ≤ _ at b
  have := Triple.sixteen p
  have := Triple.extraCost F
  unfold effective at e
  refine ⟨⟨V,n,by omega,k,a,?_⟩,?_,by omega,by omega,by omega,fun _ m => feesTight (by omega) m⟩
  · intro y m u
    apply Classical.byContradiction
    intro no
    have old := rootOfVisible p.ok m (by simp [quiet,u])
    have actY : ∀ x ∈ key y::V, act x := by
      intro x t
      rcases List.mem_cons.mp t with rfl|t
      · rwa [actKey]
      exact a _ t
    have := s _ (List.nodup_cons.mpr ⟨no,n⟩) (List.cons_subset.mpr ⟨old,k⟩) actY
    rw [List.length_cons] at this
    omega
  change (F.filter Triple.live).length + TwoHoles.fees F = 40
  omega
#print axioms oddClean76
end
end MC.Cut.Strip.Fold.Triad.Exterior
