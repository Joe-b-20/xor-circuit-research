import SevenLarge
import LowRank
import Chrono
import RowScores
import PriceArithmetic

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Bipolar (distinctKeys)
open MC.Side.PureCount (Need toll OddRoom)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

theorem rankFloor (p : Valid F) (s : Triple.Pair i j) (m : 1 ≤ (M F i j).length)
    (V : List Nib) (v : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    min (6 - (P F i j).length) 4 ≤ V.length := by
  by_cases n : 2 ≤ (P F i j).length
  · have := sixWithRank p s m n V v
    omega
  have := lowRankPure p s V v
  omega

private theorem nonzeroFace (x : MC.Side.Val) (m : x ∈ P F i j) : MC.Side.PureCount.lo x ≠ 0 := by
  obtain ⟨g,r,rfl⟩ := List.mem_map.mp m
  have h := (List.mem_filter.mp r).2
  have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have q : ∀ x : MC.Side.Val, MC.Side.PureCount.lo x = 0 →
      x ∈ MC.Side.base ++ MC.Side.targets := by native_decide
  intro e
  have t := List.contains_iff_mem.mpr (q _ e)
  rw [t] at k
  contradiction

/-- Compare the number of distinct labels needed to build the pure side
    with both upper bounds on the mixed contacts. -/
theorem axisNeeds (p : Valid F) (s : Triple.Pair i j) (m : 1 ≤ (M F i j).length)
    (U : List (Nib × Nib))
    (cells : ∀ a b : Nib, (a,b) ∈ U ↔ ∃ g ∈ M F i j, nib i (val g) = a ∧ nib j (val g) = b) :
    Need (P F i j).length (distinctKeys Prod.fst U).length
      (distinctKeys Prod.snd U).length U.length := by
  refine ⟨MC.Bipolar.length ..,rankFloor p s m _ ?_,?_⟩
  · intro g w
    exact nibIncl (MC.Bipolar.mem Prod.fst ((cells _ _).mpr ⟨g,w,rfl,rfl⟩))
  intro small
  obtain ⟨S,nd,cover,left,right⟩ := MC.Bipolar.rowScores U
  obtain ⟨T,tri,cheap⟩ := MC.Side.PureCount.triangleBudget (P F i j) small (nonzeroFace (F:=F) (i:=i) (j:=j))
  obtain ⟨V,v,_,_,_,bill⟩ := Chrono.bound p s U cells S nd cover T tri
  have r := rankFloor p s m V v
  change (distinctKeys MC.Side.PureCount.lo
    (MC.Side.base ++ MC.Side.targets ++ P F i j)).length + V.length ≤ 5 + S.length + T.length at bill
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
#print axioms MC.Cut.Strip.Fold.Triad.TwoGap.Shear.axisNeeds
