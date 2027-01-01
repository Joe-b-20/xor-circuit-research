import SecondNine
import FreeReach
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

theorem ninePure (p : Routes.Valid F) (s : Triple.Pair i j) (x : 4 ≤ (P F i j).length) :
    9 ≤ (F.filter Triple.helper).length := by
  rw [P,List.length_map] at x
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have sj : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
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

theorem pureSize (F : List Gate) (s : Triple.Pair i j) :
    (P F i j).length + (P F j i).length + (M F i j).length ≤ (F.filter Triple.helper).length := by
  have u {k : Nat} (v : k = 0 ∨ k = 3) (e : Gate) (m : aux k e) :
      Triple.helper e ∧ nib k (val e) ≠ 0 := by
    have r : ¬terminal e := fun t => Triple.disjoint _ v t m
    have d := (Bool.and_eq_true_iff.mp m).1
    refine ⟨by simp [Triple.helper,r,d],?_⟩
    intro z
    have y : face k (val e) ∈ MC.Side.base := by
      rw [face,z];exact (show ∀ w : Nib, w ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    simp [aux,y] at m
  unfold P M
  rw [List.length_map,List.length_map]
  induction F with
  | nil => simp
  | cons g G ih =>
    have a : pureHelper i j g → Triple.helper g ∧ nib i (val g) ≠ 0 ∧ nib j (val g) = 0 := by
      intro t
      obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp t
      have l := u (s.imp And.left And.left) g b
      exact ⟨l.1,l.2,beq_iff_eq.mp d⟩
    have b : pureHelper j i g → Triple.helper g ∧ nib j (val g) ≠ 0 ∧ nib i (val g) = 0 := by
      intro t
      obtain ⟨b,d⟩ := Bool.and_eq_true_iff.mp t
      have l := u (s.symm.imp And.right And.right) g b
      exact ⟨l.1,l.2,beq_iff_eq.mp d⟩
    have d : (Triple.helper g && nib i (val g) != 0 && nib j (val g) != 0) →
        Triple.helper g ∧ nib i (val g) ≠ 0 ∧ nib j (val g) ≠ 0 := by simp [and_assoc]
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem twoMixed (p : Routes.Valid F) (s : Triple.Pair i j)
    (l : (F.filter Triple.helper).length ≤ 9) : 2 ≤ (M F i j).length := by
  obtain ⟨a,m,b,n,d,e,v,w,u,t,z⟩ := varies p s l
  have ne : a ≠ b := by intro h;subst b;contradiction
  have x : a ∈ M F i j := List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨d,bne_iff_ne.mpr v⟩,bne_iff_ne.mpr w⟩⟩
  have y : b ∈ M F i j := List.mem_filter.mpr ⟨n,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨e,bne_iff_ne.mpr u⟩,bne_iff_ne.mpr t⟩⟩
  exact subLen (xs:=[a,b]) (ys:=M F i j) (by simp [ne]) (by intro k q;rcases List.mem_cons.mp q with rfl|h;exact x;rw [List.mem_singleton.mp h];exact y)

theorem tenPure (p : Routes.Valid F) (s : Triple.Pair i j) (x : 4 ≤ (P F i j).length)
    (y : 4 ≤ (P F j i).length) : 10 ≤ (F.filter Triple.helper).length := by
  apply Nat.le_of_not_gt;intro l
  have := twoMixed p s (by omega)
  have := pureSize F s
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
