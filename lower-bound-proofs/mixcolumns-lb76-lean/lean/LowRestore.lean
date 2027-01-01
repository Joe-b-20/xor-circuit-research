import RestoreKey
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh TwoGap
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
variable {F G L : List Gate} {g : Gate} {x y z : Mask}

private theorem chargedActive (L : List Gate) :
    (L.filter charged).filter (fun g => Triple.act (val g)) = L.filter Triple.live := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have n : Triple.act (val g) → Triple.quiet (val g) = false := fun e => by simp [Triple.quiet,e]
    simp only [List.filter_cons]
    split
    · rw [List.filter_cons,ih]
      simp only [charged,Seventh.incoming,Triple.live,Triple.feed] at *
      grind
    rw [ih]
    simp only [charged,Seventh.incoming,Triple.live,Triple.feed] at *
    grind

theorem lowRestore {K : Mask} {f : Mask → Mask} {L : List Gate}
    (p : Valid F) (wk : containsAll (0::inputs) L) (hit : K ∈ wires0 L)
    (fin : ∀ x ∈ outputs, ¬Triple.quiet x → f x ∈ wires0 L ∧
      (f x = key x ∨ f x = key x ^^^ K)) :
    26 ≤ (L.filter (fun g => Triple.act (val g))).length +
      (outputs.filter (fun x => !Triple.quiet x && key x != K && f x != key x)).length := by
  obtain ⟨G,q,s⟩ := restoreKeyList p wk hit fin
  have t := ((s.trans List.filter_sublist).filter (fun g => Triple.act (val g))).length_le
  rw [chargedActive,List.filter_append,List.length_append] at t
  have z := Nat.le_trans (joint26 q) t
  rw [Nat.add_comm]
  apply Nat.le_trans z
  apply Nat.add_le_add_right
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (List.length_map _))

#print axioms lowRestore
end
end MC.Cut.Strip.Fold.Triad.Exterior
