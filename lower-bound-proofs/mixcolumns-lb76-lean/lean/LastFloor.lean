import Fast036
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
theorem lastFloor (p : Valid F) (h : totalCost F ≤ 88) :
    35 ≤ blockCost F 5 + blockCost F 6 + blockCost F 7 + Joint.paid F.root 1 + Joint.paid F.root 2 + Joint.paid F.root 4 ∧
    37 ≤ blockCost F 2 + blockCost F 6 + blockCost F 7 + Joint.paid F.root 1 + Joint.paid F.root 4 + Joint.paid F.root 5 ∧
    37 ≤ blockCost F 2 + blockCost F 5 + blockCost F 6 + Joint.paid F.root 1 + Joint.paid F.root 4 + Joint.paid F.root 7 := by
  have y := (shape88 p h).two_lo
  have z := (shape88 p h).six_lo
  have w := (shape88 p h).seven_lo
  obtain ⟨_,b,d,_⟩ := priceLeft p h
  have c : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have e : 12 ≤ blockCost F 6 + gain F 5 := (linkCost p (i:=6) (by decide)).2.1
  obtain ⟨_,g,i,j⟩ := gainBound p (i:=5) (by decide)
  have r : gain F 5 = 2 → 3 ≤ Joint.paid F.root 5 :=
    fun m => (charge p (i:=5) (by decide)).2.1 (i.mp m)
  obtain ⟨a,m,f,t,_⟩ := paidFacts p h
  have := (floor036parts p h).2.1
  exact ⟨by omega,by omega,by omega⟩
end
end MC.Cut.Strip.Bundle.Stage
