import JointRead

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes TwoHoles

variable {T W : List (Nib × Mask)} {U V : List Nib}

theorem movedLength (x y : Mask) (W : List (Nib × Mask)) : (moved x y W).length ≤ W.length := by
  have e := (List.filter_append_perm (fun a : Nib × Mask => a.2 == x) W).length_eq
  rw [List.length_append] at e
  change (atX x W).length + (rest x W).length = W.length at e
  rw [moved]
  split
  · omega
  next h =>
    have t : (atX x W).length ≠ 0 := by
      intro z
      rw [← massHit, List.eq_nil_of_length_eq_zero z] at h
      exact h rfl
    rw [List.length_cons]
    omega

/-- Adding the same reserve to both sides before subtracting three
preserves the move bound, since the active list never grows. -/
theorem enterBudget (g : Gate) (q : known T U) (m : mass W = 0) (h : known W U) (n : Nat) :
    ∃ V, known (joinQ g T W) V ∧ known (moved (val g) (tail g) W) V ∧
      V.length + (joinQ g T W).length + ((moved (val g) (tail g) W).length + 2*n - 3) ≤
        U.length + T.length + (W.length + 2*n - 3) + (if allExt g then 1 else 0) := by
  obtain ⟨V,sub,v,c,b⟩ := moveStep (val g) (tail g) m h
  have u : known T V := fun _ i => (q _ i).imp_right (fun a => sub a)
  have l := movedLength (val g) (tail g) W
  refine ⟨V,?_,v,?_⟩
  · rw [joinQ]
    split
    · intro a ma
      rcases List.mem_cons.mp ma with rfl|t
      · exact c
      · exact u a t
    · exact u
  rw [joinQ]
  split
  · rw [List.length_cons]
    omega
  · omega

end MC.Cut.Strip.Fold.Triad.Exterior
