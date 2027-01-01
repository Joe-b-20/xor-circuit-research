import StageCross
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan}

theorem tight0157Size (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 7 ≤
      45 + Joint.paid F.root 2 + Joint.paid F.root 3) :
    Joint.paid F.root 6 = 0 ∧ 3 ≤ Joint.paid F.root 7 ∧ size F 7 ≤ 9 := by
  obtain ⟨z,t,_⟩ := tight0157 p h
  have d := (charge p (i:=7) (by decide)).2.1 t
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x6 := six p
  have x7 := seven p
  have a := (firstStep p).1
  have b := (linkFive p).1
  exact ⟨z,d,by omega⟩

theorem cross36 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 7 + 32 ≤
      F.root.length + Joint.paid F.root 2 + Joint.paid F.root 3)
    (q : Joint.kept F.root + size F 0 + size F 1 + size F 5 + 43 ≤
      F.root.length + Joint.paid F.root 2 + Joint.paid F.root 3 + Joint.paid F.root 6) :
    78 ≤ F.root.length := by
  apply Nat.le_of_not_gt;intro e
  have c := clean0157 p
  obtain ⟨z,_,d⟩ := tight0157Size p (by omega)
  omega

end
end MC.Cut.Strip.Bundle.Stage
