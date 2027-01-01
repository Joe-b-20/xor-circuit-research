import FixedLiftSide
import FixedLowSix
import OddMixed
import LowRank

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act face)
open Seventh (highOnly)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {i j : Nat} {a : Nib}

private theorem fixedPairSide (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j)
    (fixed : ∀ z ∈ wires F, nib i z ≠ 0 → nib j z ≠ 0 → nib i z = a)
    (n : (F.filter (own j)).length ≤ 6)
    (c : Conflict F x y) (u : nib i x ≠ 0) (z : nib j x = 0) : False := by
  have same : nib i x = nib i y ∧ nib j x = nib j y := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨c.zero,c.three⟩
    exact ⟨c.three,c.zero⟩
  have diff := c.different
  have either : (odd x ∧ odd y = false) ∨ (odd y ∧ odd x = false) := by
    unfold odd parity
    unfold parity at diff
    bv_decide
  have w := same.2.symm.trans z
  rcases either with ⟨ox,oy⟩ | ⟨oy,ox⟩
  · exact pairedImpossibleFixed p d s fixed n c.left c.right u same.1 ox oy z w
  exact pairedImpossibleFixed p d s fixed n c.right c.left (same.1 ▸ u) same.1.symm oy ox w z

/-- With only the four required high-only gates, thirteen helpers must
    mix at least two distinct low pairs. -/
theorem distinctMixed (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (cap : (F.filter Triple.helper).length ≤ 13) :
    ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ lowKey x ≠ lowKey y := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have pos : 1 ≤ (M F 0 3).length := by
    apply Nat.le_of_not_gt
    intro n
    have := isolatedFourteen p d (by omega)
    omega
  obtain ⟨g,v⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨m,k⟩ := List.mem_filter.mp v
  obtain ⟨b,j⟩ := Bool.and_eq_true_iff.mp k
  have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp b).2
  have w := bne_iff_ne.mp j
  refine ⟨val g,List.mem_append_left _ (List.mem_map_of_mem m),a,w,?_⟩
  apply Classical.byContradiction
  intro no
  have same (y : Mask) (q : y ∈ wires F) (u : nib 0 y ≠ 0) (z : nib 3 y ≠ 0) :
      nib 0 y = nib 0 (val g) ∧ nib 3 y = nib 3 (val g) :=
    Prod.mk.inj (show lowKey y = lowKey (val g) from
      (Classical.byContradiction (fun h => no ⟨y,q,u,z,h⟩) : lowKey (val g) = lowKey y).symm)
  have first (y : Mask) (q : y ∈ wires F) (u : nib 0 y ≠ 0) (z : nib 3 y ≠ 0) :=
    (same _ q u z).1
  have second (y : Mask) (q : y ∈ wires F) (z : nib 3 y ≠ 0) (u : nib 0 y ≠ 0) :=
    (same _ q u z).2
  have off (x : Mask) (u : x ∈ wires F) (b : act x = false) (o : odd x = false) :
      nib 7 x = 0 ∨ nib 7 x = 0 := .inl (noEven p d u b o)
  have l := fixedLowSix p s off first
  have r := fixedLowSix p t off second
  rw [P,List.length_map] at l r
  have := pureLeOwn s F
  have := pureLeOwn t F
  have := size F s
  obtain ⟨x,y,c⟩ := conflictHi p (by omega)
  have ax0 : nib 0 x ≠ 0 ∨ nib 3 x ≠ 0 := by
    have h := bne_iff_ne.mp c.ax
    unfold stripe at h
    unfold nib
    bv_decide
  by_cases left : nib 0 x = 0
  · exact fixedPairSide p d t second (by omega) c (ax0.resolve_left (by simp [left])) left
  by_cases right : nib 3 x = 0
  · exact fixedPairSide p d s first (by omega) c left right
  obtain ⟨u,mu,fu,_⟩ := fullMixed p s c.left left right
  obtain ⟨v,mv,fv,_⟩ := fullMixed p s c.right (c.zero ▸ left) (c.three ▸ right)
  obtain ⟨h,e⟩ := List.length_eq_one_iff.mp (show (M F 0 3).length = 1 by omega)
  rw [e] at mu mv
  have eq := (List.mem_singleton.mp mu).trans (List.mem_singleton.mp mv).symm
  rw [eq] at fu
  have f := fu.symm.trans fv
  have q := c.different
  unfold face at f
  unfold parity at q
  bv_decide

#print axioms distinctMixed
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
