import FirstMixed

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Footprint Routes Triple
open MC.Side (Reach)

set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat} {x y : Mask}

private theorem freeHeight (w : Nib) : w ++ (0 : Nib) ∈ MC.Side.base :=
  (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) w

private def held (H : List MC.Side.Val) (i j : Nat) (x : Mask) :=
  (nib i x = 0 → Reach H (face j x)) ∧ ∃ t : Nib, Reach H (t ++ nib j x)

private theorem liftHeight {H : List MC.Side.Val} (m : face j x ∈ MC.Side.targets ∨ face j x ∈ H)
    (r : ∃ t : Nib, Reach H (t ++ nib j y)) (s : nib j x = nib j y) : Reach H (face j x) := by
  obtain ⟨t,v⟩ := r
  have e : (t ++ nib j y) ^^^ ((t ^^^ nib 7 x) ++ (0 : Nib)) = face j x := by
    unfold face
    rw [s]
    bv_decide
  have h := Reach.step v (.base (freeHeight (t ^^^ nib 7 x))) (by rw [e];exact m)
  rwa [e] at h

/-- A gate with all three j projections nonzero may only combine pure
    wires. Every other gate preserves a j nibble or returns it to zero. -/
theorem triangleReach (p : Valid F) (s : Triple.Pair i j)
    (z : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      nib i (val g) = 0 ∧ nib i g.1 = 0 ∧ nib i g.2 = 0) :
    ∀ t ∈ MC.Side.targets, Reach (P F j i) t := by
  let H := P F j i
  have sj : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have rev : Triple.Pair j i := s.symm.imp And.symm And.symm
  have ok (x : Mask) (u : x ∈ wires F) : held H i j x := by
    apply ancestors (P := held H i j) p.ok.1 _ _ u
    · intro a m _
      have r : Reach H (face j a) := .base (faceInputs sj (List.mem_map.mpr ⟨a,m,rfl⟩))
      exact ⟨fun _ => r,_,r⟩
    intro g m l r
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    by_cases h : nib i (val g) = 0
    · suffices q : Reach H (face j (val g)) from ⟨fun _ => q,_,q⟩
      by_cases b : face j (val g) ∈ MC.Side.base
      · exact .base b
      have active : nib j (val g) ≠ 0 := by intro v;apply b;unfold face;rw [v];exact freeHeight _
      have same : nib i g.1 = nib i g.2 := by bv_decide
      by_cases a : Triple.quiet g.1
      · have ti : nib i g.1 = 0 := (Prod.mk.inj ((quietView rev).mp a)).2
        rw [faceVal,faceQuiet sj a];simpa using r.1 (same.symm.trans ti)
      by_cases c : Triple.quiet g.2
      · have ti : nib i g.2 = 0 := (Prod.mk.inj ((quietView rev).mp c)).2
        rw [faceVal,faceQuiet sj c];simpa using l.1 (same.trans ti)
      have allowed : face j (val g) ∈ MC.Side.targets ∨ face j (val g) ∈ H := by
        by_cases d : face j (val g) ∈ MC.Side.targets
        · exact .inl d
        have live_g : Triple.live g := by simp [Triple.live,feed,a,c,faceActive sj b]
        have mg : pureHelper j i g := by simp [pureHelper,aux,live_g,b,d,h]
        exact .inr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,mg⟩,rfl⟩)
      by_cases w : nib j g.1 = 0
      · exact liftHeight allowed r.2 (by bv_decide)
      by_cases t : nib j g.2 = 0
      · exact liftHeight allowed l.2 (by bv_decide)
      obtain ⟨_,a1,a2⟩ := z g m active w t
      rw [faceVal]
      apply Reach.step (l.1 a1) (r.1 a2)
      rw [←faceVal]
      exact allowed
    refine ⟨fun d => (h d).elim,?_⟩
    by_cases a : nib j (val g) = 0
    · rw [a];exact ⟨0,.base (freeHeight _)⟩
    by_cases b : nib j g.1 = 0
    · rw [jv,b];simpa using r.2
    by_cases c : nib j g.2 = 0
    · rw [jv,c];simpa using l.2
    exact (h (z g m a b c).1).elim
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib i x == 0)).map (face j) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
  obtain ⟨v,k⟩ := List.mem_filter.mp u
  exact (ok _ (p.ok.2 _ v)).1 (beq_iff_eq.mp k)

theorem triangleFive (p : Valid F) (s : Triple.Pair i j)
    (z : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      nib i (val g) = 0 ∧ nib i g.1 = 0 ∧ nib i g.2 = 0) :
    5 ≤ (P F j i).length :=
  MC.Side.lower _ (triangleReach p s z)

theorem triangleEleven (p : Valid F) (s : Triple.Pair i j)
    (mixed : 1 ≤ (M F 0 3).length)
    (z : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      nib i (val g) = 0 ∧ nib i g.1 = 0 ∧ nib i g.2 = 0) :
    11 ≤ (F.filter Triple.helper).length := by
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos mixed
  obtain ⟨w,q⟩ := List.mem_filter.mp m
  have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).2
  have b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp q).2
  have both : nib j (val g) ≠ 0 ∧ nib i (val g) ≠ 0 := by
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨b,a⟩
    exact ⟨a,b⟩
  have wire : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem w)
  have := sixPlusPure p (show Triple.Pair j i from s.symm.imp And.symm And.symm) wire both.1 both.2
  have := triangleFive p s z
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap
