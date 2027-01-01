import SimpleCross
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
theorem ten (p : Valid F) (s : Triple.Pair i j) (z : simple F i j) :
    10 ≤ (F.filter Triple.helper).length := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have sj : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have a := pureFive p s z
  have b := Triple.five p sj MC.Side.lower
  have u {k : Nat} (v : k = 0 ∨ k = 3) (e : Gate) (m : aux k e) : Triple.helper e := by
    have r : ¬terminal e := fun t => Triple.disjoint _ v t m
    have d := (Bool.and_eq_true_iff.mp m).1
    simp [Triple.helper,r,d]
  have sub (G : List Gate) : (G.filter (pureHelper i j)).length + (G.filter (aux j)).length ≤
      (G.filter Triple.helper).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have t : pureHelper i j g → Triple.helper g := fun m => u si g (Bool.and_eq_true_iff.mp m).1
      have v := u sj g
      have d : pureHelper i j g → ¬aux j g := by
        intro q r
        have n := beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).2
        have y : face j (val g) ∈ MC.Side.base := by
          rw [face,n];exact (show ∀ w : Nib, w ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
        simp [aux,y] at r
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := sub F
  omega

def DoubleLow (F : List Gate) (i j : Nat) :=
  ∃ a ∈ F, ∃ b ∈ F, Triple.helper a ∧ Triple.helper b ∧
    nib i (val a) ≠ 0 ∧ nib j (val a) ≠ 0 ∧ nib i (val b) ≠ 0 ∧ nib j (val b) ≠ 0 ∧
    nib i (val a) ≠ nib i (val b)

theorem varies (p : Valid F) (s : Triple.Pair i j) (h : (F.filter Triple.helper).length ≤ 9) :
    DoubleLow F i j := by
  apply Classical.byContradiction;intro no
  apply Nat.not_le_of_gt (show (F.filter Triple.helper).length < 10 by omega)
  apply ten p s
  intro x m y t a b c d
  apply Classical.byContradiction;intro ne
  obtain ⟨g,k,r,u,v⟩ := helperSource p s m a b
  obtain ⟨l,n,e,w,z⟩ := helperSource p s t c d
  exact no ⟨g,k,l,n,r,e,by rwa [u],by rwa [v],by rwa [w],by rwa [z],by rwa [u,w]⟩

theorem globalNine (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95) :
    (F.filter Triple.helper).length ≤ 9 := by
  obtain ⟨⟨A,m,u,v⟩,_⟩ := threeAt95 p l q
  by_cases a : 2 ∈ affected F
  · have h := u a
    have y : A ⊆ [0,2,3] := by
      simp [threeSets] at m;rcases m with rfl|rfl|rfl <;> first | decide | simp at h
    exact nine p.valid l (at95 p.valid l q).2.2.2.2.1 (u.trans y)
  have k := lastBound p l q
  rw [if_neg a] at k
  unfold LastPressure.pressure at k
  have := Triple.sixteen p.valid
  have := Triple.extraCost F
  have := Triple.eleven p.valid
  omega

theorem overlap95 (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95) :
    DoubleLow F 0 3 ∧ DoubleLow F 3 0 :=
  ⟨varies p.valid (.inl ⟨rfl,rfl⟩) (globalNine p l q),
   varies p.valid (.inr ⟨rfl,rfl⟩) (globalNine p l q)⟩

#print axioms overlap95
end
end MC.Cut.Strip.Fold.Triad.TwoGap
