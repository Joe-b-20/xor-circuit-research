import Proof057
import NewTriples
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4500000
noncomputable section
open Classical
variable {F : Plan}

theorem cut057 (p : Valid F) (h : totalCost F ≤ 88) :
    42 + Joint.paid F.root 0 + Joint.paid F.root 5 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 ∧
    38 + Joint.paid F.root 0 + Joint.paid F.root 5 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 := by
  have k := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  have b := floor057 p h
  have a := (midCost p).1
  have d : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have t : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have x := (priceLeft p h).2.2.2
  simp [blockCost,unitCost] at b a d
  constructor <;> omega

theorem cut367 (p : Valid F) (h : totalCost F ≤ 88) :
    46 + Joint.paid F.root 3 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 5 ∧
    35 + Joint.paid F.root 3 + Joint.paid F.root 4 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 := by
  have k := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  have b := (balanced p h).1
  obtain ⟨_,_,v,t,_,w,_⟩ := paidFacts p h
  have a := (linkCost p (i:=5) (by decide)).1
  have d : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have u := (gainBound p (i:=4) (by decide)).1
  have x : 13 ≤ blockCost F 5 + Joint.paid F.root 4 := by
    unfold allowance at u;split at u <;> first | omega | split at u <;> omega
  simp [blockCost,unitCost] at b x
  constructor <;> omega
end
end MC.Cut.Strip.Bundle.Stage
