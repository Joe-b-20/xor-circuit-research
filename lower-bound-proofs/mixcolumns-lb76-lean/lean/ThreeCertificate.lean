import Exact367
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}

theorem tight057 (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (sub : affected F ⊆ [0,5,7]) :
    40 ≤ blockCost P 2 + blockCost P 3 + Joint.paid F 1 + Joint.paid F 6 + Joint.paid F 7 ∧
    (F.filter (activePair 0 5)).length ≤ 32 := by
  have b : 40 ≤ blockCost P 2 + blockCost P 3 + Joint.paid P.root 1 + Joint.paid P.root 6 + Joint.paid P.root 7 := by
    have a1 : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
    have a6 : 12 ≤ blockCost P 7 + gain P 6 := (linkCost v (i:=7) (by decide)).2.1
    have b1 : gain P 1 ≤ Joint.paid P.root 1 := (charge v (i:=1) (by decide)).1
    have b6 : gain P 6 ≤ Joint.paid P.root 6 := (charge v (i:=6) (by decide)).1
    have m := (midCost v).1
    by_cases z : Joint.paid P.root 7 ≤ 2
    · have q := quietMid v (quiet7 v z).1
      have u := (independent v).1
      have g := flowSum v
      have j := (linkCost v (i:=6) (by decide)).1
      by_cases k : Joint.paid P.root 7 = 0
      · have := (zero7 v t k).2.2.2.2.2.2;omega
      by_cases h : blockCost P 7 = 10
      · have := (charge v (i:=6) (by decide)).2.1 ((gainBound v (i:=6) (by decide)).2.2.1.mp (by
          have := (gainBound v (i:=6) (by decide)).2.1;omega))
        omega
      have r := (linkCost v (i:=7) (by decide)).1
      have d := (headCost v).2.2
      have w := (gainBound v (i:=1) (by decide)).2.1
      have f : gain P 1 = 2 := by
        unfold Bundle.Stage.allowance at d;split at d <;> first | omega | split at d <;> omega
      have := (charge v (i:=1) (by decide)).2.1 ((gainBound v (i:=1) (by decide)).2.2.1.mp f)
      omega
    omega
  rw [a] at b
  refine ⟨b,?_⟩
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  rw [a] at k
  simp [blockCost,unitCost,a] at b
  have u2 := e (2) (by decide)
  have u3 := e (3) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u2 u3
  have s : [2, 3, 4] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 5 (by native_decide) (by native_decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (5:Nat) ≠ 0),Nat.add_zero] at q
  omega

def PairCounts (F : List Gate) : Prop :=
  (affected F = [0,5,7] ∧ 31 ≤ (F.filter (activePair 0 5)).length ∧ (F.filter (activePair 0 5)).length ≤ 32 ∧
    Joint.paid F 6 + Joint.paid F 7 ≤ 4) ∨
  (affected F = [3,6,7] ∧ (F.filter (activePair 3 6)).length = 31 ∧ Joint.paid F 7 = 1 ∧
    Joint.paid F 4 ≤ 1 ∧ 3 ≤ Joint.paid F 1 ∧ 3 ≤ Joint.paid F 6)

theorem traceCounts (p : Valid F) (l : F.length ≤ 76) (q : Trace F) : PairCounts F := by
  obtain ⟨P,a,v,t,k,e,_⟩ := q.planExists
  rcases k with ⟨s,_,d,c⟩|⟨s,b,_⟩
  · exact .inl ⟨s,c,(tight057 p l a v e (by omega) (by rw [s];decide)).2,d⟩
  obtain ⟨z,y,x,w,_,_,_,_,_,_,g⟩ := tight367 p l a v e (by omega) (by rw [s];decide) b
  exact .inr ⟨s,g,z,y,x,w⟩

theorem split96 (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    (Trace F ∧ PairCounts F) ∨ ((affected F).length = 4 ∧ (branchBlocks F).length = 0 ∧ Saturated F) := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  exact (route96 ok l r).imp_left (fun q => ⟨q,traceCounts p l q⟩)
#print axioms split96
end
end MC.Cut.Strip.Fold.Triad.Core.Three
