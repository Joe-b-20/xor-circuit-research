import TwoTraces
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}

theorem thin5 (v : Bundle.Valid P) (q : blockCost P 5 + Joint.paid P.root 4 ≤ 12) :
    22 ≤ blockCost P 5 + blockCost P 6 ∧ 11 ≤ blockCost P 5 := by
  have a : 12 ≤ blockCost P 5 + gain P 4 := (linkCost v (i:=5) (by decide)).2.1
  have b : 12 ≤ blockCost P 6 + gain P 5 := (linkCost v (i:=6) (by decide)).2.1
  have c : 10 ≤ blockCost P 6 := (linkCost v (i:=6) (by decide)).1
  have d := (gainBound v (i:=4) (by decide)).1
  have u : Joint.paid P.root 4 ≤ 1 := by
    unfold Bundle.Stage.allowance at d;split at d <;> first | omega | split at d <;> omega
  by_cases f : Zones.feeds (Bundle.W P 5)
  · have k := (linkCost v (i:=5) (by decide)).2.2 f
    rw [show prev 5 = 4 by decide] at k
    obtain ⟨r,_,_,_,s,_⟩ := stagePoints P 4
    have h : MC.Cut.cost (Bundle.W P 4) ≤ Joint.paid P.root 4 := Bundle.entryPrice v.fr (by decide)
    have := s (by omega)
    omega
  have w := (gainBound v (i:=5) (by decide)).2.1
  have y : gain P 5 ≠ 2 := fun e => f ((gainBound v (i:=5) (by decide)).2.2.1.mp e)
  have k : gain P 4 ≤ Joint.paid P.root 4 := (charge v (i:=4) (by decide)).1
  omega

theorem tight367 (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (sub : affected F ⊆ [3,6,7])
    (b : blockCost P 0 + blockCost P 2 + Joint.paid F 7 = 33) :
    Joint.paid F 7 = 1 ∧ Joint.paid F 4 ≤ 1 ∧ 3 ≤ Joint.paid F 1 ∧ 3 ≤ Joint.paid F 6 ∧
    blockCost P 0 = 22 ∧ blockCost P 2 = 10 ∧ blockCost P 3 = 25 ∧
    blockCost P 5 + Joint.paid F 4 = 12 ∧ blockCost P 5 + blockCost P 6 = 22 ∧
    blockCost P 7 = 10 ∧ (F.filter (activePair 3 6)).length = 31 := by
  rw [←a] at b
  have w : 12 ≤ blockCost P 5 + gain P 4 := (linkCost v (i:=5) (by decide)).2.1
  have f : gain P 4 ≤ Joint.paid P.root 4 := (charge v (i:=4) (by decide)).1
  have o := (independent v).1
  have s := flowSum v
  have m := (midCost v).1
  have y := (linkCost v (i:=6) (by decide)).1
  have z := (linkCost v (i:=7) (by decide)).1
  have d : 1 ≤ Joint.paid P.root 5 := by
    have j := quietMid v (quiet7 v (by omega)).1
    have u : 12 ≤ blockCost P 6 + gain P 5 := (linkCost v (i:=6) (by decide)).2.1
    have h : gain P 5 ≤ Joint.paid P.root 5 := (charge v (i:=5) (by decide)).1
    omega
  have q : blockCost P 5 + Joint.paid P.root 4 = 12 := by
    by_cases j : blockCost P 5 + Joint.paid P.root 4 ≤ 12
    · omega
    have := cut367 p a v e sub (by omega) (by omega)
    omega
  obtain ⟨i,j⟩ := thin5 v (by omega)
  have h0 := (headCost v).2.2
  have h2 := (linkCost v (i:=2) (by decide)).1
  have zero : blockCost P 0 = 22 := by
    unfold Bundle.Stage.allowance at h0
    split at h0 <;> first | omega | split at h0 <;> omega
  have c1 := (charge v (i:=1) (by decide)).2.1 ((gainBound v (i:=1) (by decide)).2.2.1.mp (by
    have u : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
    have := (gainBound v (i:=1) (by decide)).2.1;omega))
  have c6 := (charge v (i:=6) (by decide)).2.1 ((gainBound v (i:=6) (by decide)).2.2.1.mp (by
    have u : 12 ≤ blockCost P 7 + gain P 6 := (linkCost v (i:=7) (by decide)).2.1
    have := (gainBound v (i:=6) (by decide)).2.1;omega))
  rw [a] at b q d c1 c6
  refine ⟨by omega,by omega,c1,c6,zero,by omega,by omega,q,by omega,by omega,?_⟩
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  rw [a] at k
  simp [blockCost,unitCost,a] at b q
  have u0 := e (0) (by decide)
  have u2 := e (2) (by decide)
  have u5 := e (5) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u0 u2 u5
  have s : [0, 1, 2, 5] ⊆ positions := by decide
  have bill := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 3 6 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 3),Nat.add_zero] at bill
  have cap : 30 < (F.filter (activePair 3 6)).length := by
    apply Nat.lt_of_not_ge;intro g
    have bill2 := price367 p sub (SingleSupport.away36 p g)
    omega
  omega
end
end MC.Cut.Strip.Fold.Triad.Core.Three
