import Bridge76
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Distance
set_option maxHeartbeats 5200000
set_option maxRecDepth 8500

def tokens : List (Mask × Mask) :=
  inputs.map (fun x => (x,0)) ++ (List.range 32).map (fun i => (col i,stamp (unit i)))

def repeaters : Word := (candidates true).map Prod.fst
def doubles (R : Word) := R.flatMap fun h => R.map fun i => h ^^^ i

/-- A meet-in-the-middle test. Nonzero boundary triples cannot be sums
of three helpers that each admit two distinct boundary triples. -/
@[noinline] def good (R : Word) (S : List (Mask × Mask)) :=
  let P := Std.HashSet.ofList (doubles R)
  S.all fun a => S.all fun b => S.all fun c =>
    (a.2 ^^^ b.2 ^^^ c.2 == 0) ||
    R.all fun h => !(P.contains (a.1 ^^^ b.1 ^^^ c.1 ^^^ h))

theorem checked : good repeaters tokens = true := by native_decide

end MC.Island
