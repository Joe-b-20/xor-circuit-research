import OddBasis
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh


/-- Each odd shear loses at most one helper, and preserves the low
    values of mixed helpers. Thus a side with four pure helpers must
    contain the low component of every odd conflict. -/
theorem oddOwn (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) :
    (F.filter (own j)).length ≤ 4 ∧
    ((F.filter (own j)).length = 4 → ∀ x y, Conflict F x y → nib j x = 0) := by
  have pos := fourOddMixed p d n
  have pos' : 1 ≤ (M F i j).length := by
    have := size F s
    have := size F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have lim (x y) (w : Conflict F x y) :
      (F.filter (own j)).length ≤ 4 ∧
      ((F.filter (own j)).length = 4 → nib j x = 0) := by
    obtain ⟨G,q⟩ := cutAt p n w
    obtain ⟨g,m⟩ := List.exists_mem_of_length_pos pos'
    obtain ⟨h,mh,_⟩ := q.keepNib p n w s m
    have lo := threeOwn q.valid s q.cost mh
    obtain ⟨a,b⟩ := q.tallyBound n (ownTag j)
    unfold tally at a b
    rw [ownTagEq s] at a b
    refine ⟨by omega,?_⟩
    intro e
    apply Classical.byContradiction
    intro v
    have t := b (by rw [ownTagMem s];exact beq_eq_false_iff_ne.mpr v)
    omega
  obtain ⟨x,y,w⟩ := conflictHi p d
  exact ⟨(lim _ _ w).1,fun u _ _ a => (lim _ _ a).2 u⟩

theorem fourMixedShape (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (n : (F.filter Triple.helper).length ≤ 11)
    (m : (M F 0 3).length ≤ 4) :
    (F.filter Triple.helper).length = 11 ∧ (M F 0 3).length = 4 ∧
    (((F.filter (own 3)).length = 4 ∧ (F.filter (own 0)).length = 3 ∧
      ∀ x y, Conflict F x y → nib 3 x = 0) ∨
     ((F.filter (own 0)).length = 4 ∧ (F.filter (own 3)).length = 3 ∧
      ∀ x y, Conflict F x y → nib 0 x = 0)) := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have e := size F s
  have b := fourOddMixed p d n
  have w : 11 ≤ (F.filter Triple.helper).length := by
    by_cases h : (F.filter Triple.helper).length ≤ 10
    · have := seven p h
      omega
    omega
  obtain ⟨a,u⟩ := oddOwn p d n s
  obtain ⟨c,v⟩ := oddOwn p d n t
  refine ⟨by omega,by omega,?_⟩
  by_cases l : (F.filter (own 3)).length = 4
  · exact .inl ⟨l,by omega,u l⟩
  exact .inr ⟨by omega,by omega,v (by omega)⟩

#print axioms fourMixedShape
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
