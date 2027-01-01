import SeparationResult
open MC MC.Cut MC.Cut.Strip MC.Cut.Strip.Fold MC.Cut.Strip.Fold.Triad
open MC.Cut.Strip.Fold.Triad.Exterior

/-- Numerical checks on the included physical witness. -/
example : [witness.length, Exterior.visible witness, (witness.filter Seventh.incoming).length,
    (witness.filter charged).length, over witness, (witness.filter TwoHoles.aux2).length,
    (witness.filter Triple.live).length, (witness.filter Triple.helper).length,
    (TwoGap.M witness 0 3).length, (witness.filter QuietRoutes.pure2).length] =
    [88, 51, 15, 36, 0, 9, 29, 13, 0, 9] := by native_decide

example : evenActive witness := by
  intro x w a
  have t : (wires witness).all (fun y => !Triple.act y || !TwoGap.Shear.odd y) := by native_decide
  simpa [a] using List.all_eq_true.mp t x w

example : ∀ x ∈ wires witness, nib 0 x = 0 ∨ nib 3 x = 0 := by
  intro x m
  have t : (wires witness).all (fun y => decide (nib 0 y = 0 ∨ nib 3 y = 0)) := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp t _ m)
