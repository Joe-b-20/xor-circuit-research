import Coverage

namespace MC.Cut.Strip.Bundle
open Joint MC.Footprint
theorem missing90 {F : Plan} (p : Valid F) (l : W F 1=0) (m : W F 2=0) :
    90 ≤ kept F.root + (positions.map (size F)).sum := by
  apply Nat.le_of_not_gt;intro small
  have u := endStep p l m
  have y := nextStep p m
  have z : 3 ≤ toll F 3 + delta F 4 := by
    apply Nat.le_of_not_gt;intro g
    have j := (mid p (automatic p (.inl (by omega)))).2.2 (.inl (by omega))
    rw [m] at j
    exact (show ¬Zones.feeds 0 by native_decide) j
  have a := (Stage.firstStep p).1
  have n := splitBound p
  have h1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have h4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  unfold leftSide rightSide at n
  have high : Stage.late F 7 = 0 := by omega
  have first : delta F 1 ≠ 0 := by
    intro e; have := leftBill p (by omega) (.inl e); omega
  have near4 := down4 p (by omega) (by omega) (by omega) (by omega)
    (atZero p (by omega) (by omega))
  have f := automatic p (show delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4 by
    by_cases b : delta F 4 = 0
    · exact .inl b
    exact .inr ⟨by omega,near4⟩)
  have j := (mid p f).2.2 (.inr ⟨high,by omega⟩)
  rw [m] at j
  exact (show ¬Zones.feeds 0 by native_decide) j
end MC.Cut.Strip.Bundle
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
theorem strongerAggregate (p : Valid F) (miss1 : MC.Cut.book 1 (stage F) = 0) (miss2 : MC.Cut.book 2 (stage F) = 0) (d : Rate) (h : ∀ r, CanSave F r (d r)) :
    90 + (blocks.map d).sum ≤ routedCost F := by
  let P := fun r => Classical.choose (h r)
  have q (r) : (P r).root = F ∧ Bundle.Valid (P r) ∧
      d r + amountIn r (Bundle.size (P r)) ≤ amountIn r (Routes.size F) :=
    Classical.choose_spec (h r)
  let f := Bundle.size (Trail.bind F P)
  have u (r) : amountIn r f = amountIn r (Bundle.size (P r)) := by
    unfold amountIn
    congr 1;apply List.map_congr_left
    intro i _
    by_cases z : block i = r
    · simp [z,f,Bundle.size,Trail.bind]
    rw [if_neg z,if_neg z]
  have b (L : List Nat) :
      (L.map d).sum + (L.map fun r => amountIn r f).sum ≤
      (L.map fun r => amountIn r (Routes.size F)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,u]
      have := (q i).2.2;omega
  have t := b blocks
  rw [Trail.account,Trail.account] at t
  have y : 90 ≤ kept F + (positions.map f).sum :=
    Bundle.missing90 (bindOK p (P:=P) (fun r => ⟨(q r).1,(q r).2.1⟩)) miss1 miss2
  unfold routedCost;omega

theorem pressExtra (p : Valid F) (miss1 : MC.Cut.book 1 (stage F) = 0) (miss2 : MC.Cut.book 2 (stage F) = 0) :
    90 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have z := strongerAggregate p miss1 miss2 _ (floorIn p)
  have a : (blocks.map (guaranteed F)).sum =
      2*(affected F).length + (branchBlocks F).length := by
    unfold branchBlocks affected
    generalize blocks = L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons,ih,guaranteed,List.filter_cons]
      by_cases c : crosses F i
      · rw [if_pos c,if_pos (decide_eq_true c),List.length_cons,List.filter_cons]
        by_cases v : ¬Single F (atBlock i) ∨ Forked F i
        · rw [if_pos v,if_pos (decide_eq_true v),List.length_cons];omega
        rw [if_neg v,if_neg (fun w => v (of_decide_eq_true w))];omega
      rw [if_neg c,if_neg (fun a => c (of_decide_eq_true a))];omega
  omega





theorem richExtra (p : Valid F)
    (h : routedCost F ≤ 89 + 2*(affected F).length + (branchBlocks F).length) : Rich F := by
  apply Classical.byContradiction;intro z
  have a := missing p (i:=1) (by decide) (fun l => z ⟨1,.inl rfl,l⟩)
  have b := missing p (i:=2) (by decide) (fun l => z ⟨2,.inr rfl,l⟩)
  have := pressExtra p a b
  omega
end Bridge

end
end MC.Cut.Strip.Fold
