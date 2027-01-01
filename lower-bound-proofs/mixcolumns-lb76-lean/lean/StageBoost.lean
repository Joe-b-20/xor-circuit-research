import StageSingle
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan}

theorem highEmptyStep (p : Valid F) (boost : HeadBound F) (z : Joint.paid F.root 7 = 0) :
    3 ≤ toll F 0 + delta F 1 := by
  have a := (emptyHigh p z).2.2
  by_cases d : delta F 1 = 0
  · have := boost z d;omega
  omega

theorem group567Strong (p : Valid F) (boost : HeadBound F) :
    58 + Joint.paid F.root 5 + Joint.paid F.root 6 + Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 := by
  by_cases z : Joint.paid F.root 7 = 0
  · have a := highEmptyStep p boost z
    have l := (emptyHigh p z).1
    have s := summary p
    have x0 := five p
    have x1 := six p
    have x2 := seven p
    have b := (midStep p).1
    omega
  have := group567 p;omega

theorem group67Strong (p : Valid F) (boost : HeadBound F) :
    69 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 := by
  apply Nat.le_of_not_gt;intro h
  have z := tight67 p (by omega)
  have a := highEmptyStep p boost z
  have l := (emptyHigh p z).1
  have s := summary p
  have x1 := six p
  have x2 := seven p
  have b := lastSingle p
  omega

theorem group56Empty (p : Valid F) (boost : HeadBound F) (z : Joint.paid F.root 7 = 0) :
    70 + Joint.paid F.root 5 + spare F 6 + Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 := by
  have a := highEmptyStep p boost z
  have l := (emptyHigh p z).1
  have s := summary p
  have x0 := five p
  have x1 := six p
  have b := (midStep p).1
  have c := (cycleTail p).1
  omega

theorem tight56Strong (p : Valid F) (boost : HeadBound F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 ≤
      69 + Joint.paid F.root 5) :
    0 < Joint.paid F.root 7 ∧ Joint.paid F.root 6 ≤ 1 ∧
    (feeds (W F 7) → Joint.paid F.root 6 = 0) ∧ Joint.margin F.root 4 = 0 ∧ late F 4 = 0 := by
  refine ⟨?_,tight56 p h⟩
  by_cases z : Joint.paid F.root 7 = 0
  · have := group56Empty p boost z;omega
  omega
end
end MC.Cut.Strip.Bundle.Stage
