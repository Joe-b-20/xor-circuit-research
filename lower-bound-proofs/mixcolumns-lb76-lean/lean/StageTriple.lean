import StageSubset
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- Invoice with positions 2,5,6 removed. -/
theorem group256 (p : Valid F) :
    59 + Joint.paid F.root 5 + spare F 6 + Joint.margin F.root 1 + late F 1 +
      Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 7 := by
  have s := summary p
  have x0 := two p
  have x1 := five p
  have x2 := six p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).1
  omega

/-- Invoice with positions 2,6,7 removed. -/
theorem group267 (p : Valid F) :
    59 + Joint.paid F.root 6 + Joint.margin F.root 1 + late F 1 +
      Joint.margin F.root 4 + toll F 5 + late F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have x2 := seven p
  have a := ends p
  omega

/-- Removing all three tail positions returns every payment there. -/
theorem group567 (p : Valid F) :
    57 + Joint.paid F.root 5 + Joint.paid F.root 6 + Joint.paid F.root 7 +
      Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 := by
  have s := summary p
  have x0 := five p
  have x1 := six p
  have x2 := seven p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  omega

/-- The four positions that use stripe seven retain both interior payments. -/
theorem group2567 (p : Valid F) :
    49 + Joint.paid F.root 5 + Joint.paid F.root 6 + Joint.margin F.root 1 + late F 1 +
      Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 := by
  have s := group267 p
  have x := five p
  omega

theorem bound256 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 7 + 19 ≤
      F.root.length + Joint.paid F.root 5) : 78 ≤ F.root.length := by
  have := group256 p;omega

theorem bound267 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + 19 ≤
      F.root.length + Joint.paid F.root 6) : 78 ≤ F.root.length := by
  have := group267 p;omega

theorem bound567 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + 21 ≤
      F.root.length + Joint.paid F.root 5 + Joint.paid F.root 6) : 78 ≤ F.root.length := by
  have := group567 p;omega

theorem bound2567 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + 29 ≤
      F.root.length + Joint.paid F.root 5 + Joint.paid F.root 6) : 78 ≤ F.root.length := by
  have := group2567 p;omega

end
end MC.Cut.Strip.Bundle.Stage
