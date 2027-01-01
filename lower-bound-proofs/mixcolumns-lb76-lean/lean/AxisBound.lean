import AxisShear
import TwoAxisChrono

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- A pair of mixed gates distinguished on the opposite axis still needs
    six pure helpers, by the chronological closure certificate. -/
theorem twoGatesSix (p : Valid F) (s : Triple.Pair i j)
    (d : (F.filter highOnly).length ≤ 4) (pair : AxisPair F j i)
    (m : (M F i j).length = 2) : 6 ≤ (P F i j).length := by
  obtain ⟨x,mx,jx,ix,y,my,jy,iy,ne⟩ := pair
  obtain ⟨g,h,t⟩ : ∃ g h, M F i j = [g,h] := by
    generalize M F i j = A at *
    match A with
    | [g,h] => exact ⟨g,h,rfl⟩
    | [] | [_] | _::_::_::_ => simp at m
  have all (x : Mask) (w : x ∈ wires F) (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
      (nib i x = nib i (val g) ∧ nib j x = nib j (val g)) ∨
      (nib i x = nib i (val h) ∧ nib j x = nib j (val h)) := by
    obtain ⟨z,u,_,c,e⟩ := fullMixed p s w a b
    simp only [t,List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl
    · exact .inl ⟨c.symm,e.symm⟩
    exact .inr ⟨c.symm,e.symm⟩
  have diff : nib j (val g) ≠ nib j (val h) := by
    have u := all _ mx ix jx
    have v := all _ my iy jy
    bv_decide
  exact twoAxisSix p s (fun _ u z o => noEven p d u z o) diff all

/-- Each axis needs at least two different mixed labels, and at most five
    helpers can be dedicated to either individual axis. -/
theorem compactAxisBound (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) :
    AxisPair F i j ∧ (F.filter (own j)).length ≤ 5 ∧ 3 ≤ (M F i j).length := by
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  have a := compactAxisPair p s c d l h fixed
  have b := compactAxisPair p t c d l h fixed
  have m := mixedAtLeastTwo p s (by omega) (by omega)
  have bill := pureSize F s
  have three : 3 ≤ (M F i j).length := by
    apply Nat.le_of_not_gt;intro small
    have u := twoGatesSix p s (by omega) b (by omega)
    have v := twoGatesSix p t (by omega) a (by rw [swapMixed];omega)
    omega
  refine ⟨a,?_,three⟩
  apply Nat.le_of_not_gt;intro large
  have q := oppositeAtRank p s 2 (twoSignals a) (by omega)
  rw [P,List.length_map] at q
  have := pureLeOwn t F
  have := size F s
  omega

#print axioms compactAxisBound
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
