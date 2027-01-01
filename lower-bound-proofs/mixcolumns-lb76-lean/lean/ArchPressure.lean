import ArchCost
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
theorem strongAggregate (p : Valid F) (miss1 : MC.Cut.book 1 (stage F) = 0) (miss2 : MC.Cut.book 2 (stage F) = 0) (d : Rate) (h : ∀ r, CanSave F r (d r)) :
    89 + (blocks.map d).sum ≤ routedCost F := by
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
  have y : 89 ≤ kept F + (positions.map f).sum :=
    Bundle.cost89missing (bindOK p (P:=P) (fun r => ⟨(q r).1,(q r).2.1⟩)) miss1 miss2
  unfold routedCost;omega

theorem pressGap (p : Valid F) (miss1 : MC.Cut.book 1 (stage F) = 0) (miss2 : MC.Cut.book 2 (stage F) = 0) :
    89 + 2*(affected F).length + (branchBlocks F).length ≤ routedCost F := by
  have z := strongAggregate p miss1 miss2 _ (floorIn p)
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

def Useful (I : Word) (j : Nat) := ∃ y ∈ I, localTo j y ∧ y ∉ (0:Mask)::inputs
def Rich (F : List Gate) := ∃ j, (j = 1 ∨ j = 2) ∧ Useful (stage F) j

theorem missing (p : Valid F) (s : i ∈ positions) (z : ¬Useful (stage F) i) :
    MC.Cut.book i (stage F) = 0 := by
  suffices ∀ I : Word, I ⊆ stage F → MC.Cut.book i I = 0 from this _ (List.Subset.refl _)
  intro I
  induction I with
  | nil => intro _;rfl
  | cons x I ih =>
    intro l
    obtain ⟨m,n⟩ := List.cons_subset.mp l
    have e : MC.Cut.flag (nib i x) = 0 := by
      by_cases g : nib i x = 0
      · rw [g];decide
      have v : localTo i x := (stageInfo p.fr).2.2.1 _ m i s g
      have y : x ∈ (0:Mask)::inputs := by
        apply Classical.byContradiction;intro d
        exact z ⟨x,m,v,d⟩
      exact (show ∀ a ∈ atoms4, MC.Cut.flag a = 0 by native_decide) _
        (List.contains_iff_mem.mp (atomFact i s _ y))
    change MC.Cut.flag (nib i x) ||| MC.Cut.book i I = 0
    rw [e,ih n];rfl

theorem richOf (p : Valid F)
    (h : routedCost F ≤ 88 + 2*(affected F).length + (branchBlocks F).length) : Rich F := by
  apply Classical.byContradiction;intro z
  have a := missing p (i:=1) (by decide) (fun l => z ⟨1,.inl rfl,l⟩)
  have b := missing p (i:=2) (by decide) (fun l => z ⟨2,.inr rfl,l⟩)
  have := pressGap p a b
  omega
end Bridge

end
end MC.Cut.Strip.Fold
