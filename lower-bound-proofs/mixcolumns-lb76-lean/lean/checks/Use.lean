import ShiftCertificate
open MC MC.Cut MC.Cut.Strip MC.Cut.Strip.Fold MC.Cut.Strip.Fold.Triad
open MC.Cut.Strip.Fold.Triad.Physical
open MC.Cut.Strip.Fold.Triad.Exterior
open MC.Cut.Strip.Fold.Triad.TwoHoles (aux2)
variable {F : List Gate}

example (ok : Computes F) : 49 ≤ Exterior.visible F + (F.filter aux2).length :=
  joint49 ok

example (ok : Computes F) (h : evenActive F) :
    50 ≤ Exterior.visible F + (F.filter aux2).length :=
  Core.submittedEven ok h

example (ok : Computes F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    remaining76 F :=
  (Core.profiles76 ok l cl).cases

example (ok : Computes F) (l : F.length ≤ 76) (s : Lens.affected F = [0,2,3]) :
    Exterior.visible F + (F.filter aux2).length = 50 :=
  (Core.profiles023 ok l s).exactTotal

example (ok : Computes F) (cl : Clean F [5,6,7])
    (budget : over F + (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16) :
    77 ≤ F.length :=
  Core.physical77 ok cl (.inr (.inr (.inl (by omega))))

/-- The premise is open. -/
example (closed : ¬∃ G, Core.ShiftObstruction G) : MC.Optimal88 :=
  Core.optimalIffNoShift.mpr closed
