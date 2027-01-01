import MixedPlaneCheck
import PlaneBranch
import NibFit
import ReachSpace
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Triple
open MC.Side.PlaneScan (planes included checked span_ok Solvable safe)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- With precisely three pure helpers on a side, the low parts of the
    mixed wires on that side cannot lie in a two-dimensional subspace.
    The checker branches on the two parents of an unsupported target.
    Its base case also tests whether any pure wire can initiate a transfer. -/
theorem threeMixedRank (p : Valid F) (s : Triple.Pair i j) (h : (P F i j).length = 3)
    (V : List Nib) (cover : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    3 ≤ V.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨x,y,l⟩ : ∃ x y : Nib, V ⊆ [x,y] := by
    match V with
    | [] => exact ⟨0,0,by simp⟩
    | [x] => exact ⟨x,0,by simp⟩
    | [x,y] => exact ⟨x,y,List.Subset.refl _⟩
    | _::_::_::_ => simp at small;omega
  have e : nibSums [x,y] ⊆ [0,x,y,x ^^^ y] :=
    (show ∀ x y : Nib, nibSums [x,y] ⊆ [0,x,y,x ^^^ y] by native_decide) x y
  have v : nibSums V ⊆ nibSums [x,y] := nibClosure (fun _ m => nibIncl (l m))
  obtain ⟨S,r,c⟩ := List.any_eq_true.mp (included x y)
  obtain ⟨t,q⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp MC.Side.PlaneScan.checked _ r)
  have sol : Solvable S (P F i j) := by
    intro R A
    apply spaceClosed p s S R A _ (span_ok t).2
    intro g m
    exact List.contains_iff_mem.mp (List.all_eq_true.mp c _ (e (v (cover g m))))
  exact MC.Side.PlaneScan.safe (K:=[]) (J:=P F i j) 3 sol t h q

#print axioms threeMixedRank
end
end MC.Cut.Strip.Fold.Triad.TwoGap
