import StageUnique
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

theorem floor057 (p : Valid F) (h : totalCost F ≤ 88) :
    42 ≤ blockCost F 2 + blockCost F 3 + Joint.paid F.root 1 + Joint.paid F.root 6 +
        Joint.paid F.root 7 := by
  have z := (shape88 p h).mid_lo
  have y := (shape88 p h).two_lo
  have b := (priceLeft p h).2.1
  have c : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  obtain ⟨_,_,_,_,o,v,_,_,a,w⟩ := paidFacts p h
  by_cases t : feeds (W F 7)
  · have u := (a t).1
    have k := (charge p (i:=7) (by decide)).2.1 t
    omega
  have d := (w t).1
  by_cases e : 3 ≤ Joint.paid F.root 7
  · omega
  have l : late F 7 = 0 := by
    apply Classical.byContradiction;intro neq
    have := (stepCharge p (i:=7) (by decide)).1 neq;omega
  have f := (priceQuiet p h l).2.2.2.2.2
  have r := (charge p (i:=6) (by decide)).2.1 f
  omega
#print axioms floor057
end
end MC.Cut.Strip.Bundle.Stage
