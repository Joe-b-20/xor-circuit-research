import QuietSingle

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Core.Trim Exterior
def solo (h x t : Code) := sparse (h ^^^ t) ∨ (row (h ^^^ t) ∧ x = t)
def pick (a b c x y z u v t : Code) :=
  (x = t ∧ (sparse (a ^^^ t) ∨ row (a ^^^ t))) ∨ solo b y t ∨ solo c z t ∨
  a ^^^ b = t ∨ a ^^^ c = t ∨ b ^^^ c = t ∨ t = u ∨ t = v ∨ t = u ^^^ v
def mixSet (a b c x y z u t : Code) :=
  solo a x t ∨ solo b y t ∨ solo c z t ∨
  a ^^^ b = t ∨ a ^^^ c = t ∨ b ^^^ c = t ∨ t = a ∨ t = u ∨ t = a ^^^ u
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000
theorem no_pick (a b c x y z u v : Code)
    (p : pick a b c x y z u v 227)
    (q : pick a b c x y z u v 214)
    (r : pick a b c x y z u v 188)
    (s : pick a b c x y z u v 121)
    (l : pick a b c x y z u v 3632)
    (m : pick a b c x y z u v 3424)
    (n : pick a b c x y z u v 3008)
    (i : pick a b c x y z u v 1936) : False := by
  unfold pick solo sparse thin tri row Code Nib at *
  bv_decide (config := {timeout := 90})
theorem no_mixed (a b c x y z u : Code)
    (p : mixSet a b c x y z u 227)
    (q : mixSet a b c x y z u 214)
    (r : mixSet a b c x y z u 188)
    (s : mixSet a b c x y z u 121)
    (l : mixSet a b c x y z u 3632)
    (m : mixSet a b c x y z u 3424)
    (n : mixSet a b c x y z u 3008)
    (i : mixSet a b c x y z u 1936) : False := by
  unfold mixSet solo sparse thin tri row Code Nib at *
  bv_decide (config := {timeout := 90})
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three
