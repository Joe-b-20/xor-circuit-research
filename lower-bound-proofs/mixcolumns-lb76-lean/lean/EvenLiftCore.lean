import OddLiftCore
namespace MC.Side.EvenLift
open OddLift (units goals lifts search)

def offsets : List Val := [0,48,80,96,144,160,192,240]
def free (e : Val) := e :: OddLift.free

def reject (e : Val) (H : List Val) := search (H ++ goals) 15 (free e)

def test (K : List Val) : Bool :=
  (lifts K).all (fun H => (units ++ goals ++ K).all (fun y =>
    offsets.all fun e => reject e ((y ^^^ 16)::H)))

end MC.Side.EvenLift
