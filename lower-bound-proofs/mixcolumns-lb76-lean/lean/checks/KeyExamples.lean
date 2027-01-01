import KeyResult
open MC MC.Cut MC.Cut.Strip MC.Cut.Strip.Fold MC.Cut.Strip.Fold.Triad
open MC.Cut.Strip.Fold.Triad.Exterior
open MC.Cut.Strip.Fold.Triad.TwoHoles (aux2)

variable {F : List Gate}
example (ok : Computes F) : over F + 33 ≤ (F.filter charged).length := overCost33 ok
example (ok : Computes F) : over F + 47 ≤ visible F := (unrestrictedPrices ok).2.1
example (ok : Computes F) : 50 ≤ visible F + (F.filter aux2).length := joint50 ok

example (ok : Computes F) (cap : (F.filter charged).length = over F + 33) :
    13 ≤ (F.filter Triple.helper).length ∧ 29 ≤ (F.filter Triple.live).length :=
  liveAt33 ok (Nat.le_of_eq cap)

example (ok : Computes F) (sep : ¬ TwoLabels F) :
    51 ≤ visible F + (F.filter aux2).length := (priceStep ok (.inl sep)).2.2

example (ok : Computes F) (l : F.length ≤ 76) (p : QuietRoutes.Plan88 F) :
    QuietRoutes.profile F ∈ QuietRoutes.profiles11 := QuietRoutes.planEleven ok l p

example : (witness.filter charged).length - over witness = 36 := by native_decide
example : visible witness + (witness.filter aux2).length = 60 := by native_decide
