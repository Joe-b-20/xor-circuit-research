import Std

namespace MC.Cut.Strip.Fold.Triad.Wrap

def targets : List (BitVec 8) := [227,51,3,14,214,102,6,13,188,204,12,11,121,153,9,7]
def base : List (BitVec 8) := [0,1,2,4,8,16,32,64,128]

/-- Every target must admit a decomposition into two nonzero masks. -/
private def possible (x y : BitVec 8) : Bool :=
  let A := base ++ targets ++ [x,y]
  targets.all fun t => A.any fun a => a != 0 && a != t && A.contains (a ^^^ t)

private theorem failTwo : ∀ x y : BitVec 8, possible x y = false := by native_decide

theorem extraThree (H : List (BitVec 8))
    (w : ∀ t ∈ targets, ∃ a ∈ base ++ targets ++ H, ∃ b ∈ base ++ targets ++ H,
      a ^^^ b = t ∧ a ≠ 0 ∧ b ≠ 0) : 3 ≤ H.length := by
  suffices bad : ∀ x y : BitVec 8, H ⊆ [x,y] → False by
    match H with
    | [] => exact (bad 0 0 (by simp)).elim
    | [x] => exact (bad x 0 (by simp)).elim
    | [x,y] => exact (bad x y (by simp)).elim
    | _ :: _ :: _ :: _ => simp
  intro x y sub
  have lift : base ++ targets ++ H ⊆ base ++ targets ++ [x,y] := by
    intro a ha
    exact List.mem_append.mpr ((List.mem_append.mp ha).imp_right (fun m => sub m))
  have good : possible x y := by
    apply List.all_eq_true.mpr
    intro t m
    obtain ⟨a,u,b,v,e,i,j⟩ := w t m
    apply List.any_eq_true.mpr
    refine ⟨a,lift u,?_⟩
    have d : a ≠ t := by bv_decide
    have q : a ^^^ t = b := by bv_decide
    simp only [Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem, q]
    exact ⟨⟨i,d⟩,lift v⟩
  rw [failTwo] at good
  contradiction

theorem extra (H : List (BitVec 8))
    (w : ∀ t ∈ targets, ∃ a ∈ base ++ targets ++ H, ∃ b ∈ base ++ targets ++ H,
      a ^^^ b = t ∧ a ≠ 0 ∧ b ≠ 0) : 2 ≤ H.length :=
  Nat.le_trans (by decide) (extraThree H w)

end MC.Cut.Strip.Fold.Triad.Wrap
