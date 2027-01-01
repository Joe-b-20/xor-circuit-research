import LaneGeometry
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
abbrev Group := List Pick
abbrev Diagram := Nat × Mask × Group

def sortP (p : Pick) : Pick := (p.1,p.2.mergeSort fun a b => compare a b != .gt)
def normG (P : Group) := (P.map sortP).mergeSort fun a b => a.1 ≤ b.1
def diagram (l h : Mask) (t : Bool) (P : Group) : Diagram :=
  ((Nat.log2 h.toNat + (if t then 7 else 1)) % 8,l,normG P)

def formA (t : Bool) (l : Mask) (S : Group) :=
  let P := select S 2
  (select S 3).flatMap fun a =>
    (P.filter fun b => decide (a.2 ++ b.2).Nodup &&
        routeA [stamp t b.1] a.2 b.2).map fun b => diagram l b.1 t [a,b]

def formB (t : Bool) (l : Mask) (S : Group) :=
  let P := select S 2
  P.flatMap fun a =>
    (P.filter fun b => decide (a.2 ++ b.2).Nodup).flatMap fun b =>
      (P.filter fun c => decide (a.2 ++ b.2 ++ c.2).Nodup &&
          !(reduceWord (a.2 ++ b.2 ++ c.2).flatten).isEmpty).flatMap fun c =>
        ([a.1,b.1,c.1].filter fun h => directs t h a.2 b.2 c.2).map fun h =>
          diagram l h t [a,b,c]

def atlas (t : Bool) : List Diagram :=
  let raw := (tagged t).toList.flatMap fun p => formA t p.1 p.2 ++ formB t p.1 p.2
  (Std.HashSet.ofList raw).toList

def terrain (t : Bool) (T : Table) (D : Diagram) :=
  (lanes t).contains D.1 && D.2.2.any fun p =>
    p.2.length == 2 && place t (T[p.1]?.getD []) == prevSite t D.1

def land (t : Bool) :=
  let T := table (core t)
  let A := atlas t
  A.length == (if t then 768 else 384) && A.all (terrain t T)

end MC.Lane
