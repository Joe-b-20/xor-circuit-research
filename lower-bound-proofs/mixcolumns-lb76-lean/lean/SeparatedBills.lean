import PressureFour
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Dense
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

def farApart :=
  let P := Std.HashSet.ofList (pairs (core false))
  let V := heavy
  (catalogue false).all fun a => V.all fun b => !P.contains (a.2 ^^^ b.1)

theorem catalogueCheck : (catalogue false).length = 96 ∧ farApart = true := by native_decide

end MC.Lane
