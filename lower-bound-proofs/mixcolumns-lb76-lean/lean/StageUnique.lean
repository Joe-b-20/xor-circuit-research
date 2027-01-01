import StageThirteen

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
open Classical
variable {F : Plan}

/-- When the total is 88 and only thirteen stage gates are available,
    the six positions used by the links spend them in a unique way. -/
theorem rigidPayments (p : Valid F) (h : totalCost F ≤ 88) (c : activePaid F ≤ 13) :
    Joint.paid F.root 1 = 1 ∧ Joint.paid F.root 2 = 1 ∧ Joint.paid F.root 4 = 2 ∧
    Joint.paid F.root 5 = 3 ∧ Joint.paid F.root 6 = 3 ∧ Joint.paid F.root 7 = 3 ∧
    delta F 1 = 1 ∧ delta F 4 = 1 ∧ ¬near F 1 ∧ ¬near F 4 ∧
    blockCost F 0 = 21 ∧ blockCost F 3 = 25 ∧ blockCost F 5 = 11 := by
  have w : feeds (W F 7) := by
    apply Classical.byContradiction;intro n
    have := (thirteen p h).2.2 n;omega
  have r := (charge p (i:=7) (by decide)).2.1 w
  obtain ⟨a,b,d,e,_,_,_,_,k,_⟩ := paidFacts p h
  obtain ⟨u,v⟩ := k w
  unfold activePaid at c
  have p1 : Joint.paid F.root 1 = 1 := by omega
  have p2 : Joint.paid F.root 2 = 1 := by omega
  have p7 : Joint.paid F.root 7 = 3 := by omega
  have n : ¬feeds (W F 2) := by
    intro f;have := (charge p (i:=2) (by decide)).2.1 f;omega
  obtain ⟨f1,_,f4,f5,z⟩ := paidGains p h
  have g1 : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have left := (priceLeft p h).1
  have y : blockCost F 0 = 21 := by omega
  have hd := flowHead p
  obtain ⟨_,one,un⟩ := headTight p (by omega)
  have shape := shape88 p h
  have t : blockCost F 3 = 25 := by
    obtain ⟨_,x4,q4,_⟩ := gainBound p (i:=4) (by decide)
    obtain ⟨_,x5,q5,_⟩ := gainBound p (i:=5) (by decide)
    obtain ⟨_,x6,q6,_⟩ := gainBound p (i:=6) (by decide)
    have a4 : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
    have a5 : 12 ≤ blockCost F 6 + gain F 5 := (linkCost p (i:=6) (by decide)).2.1
    have a6 : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
    cases shape
    by_cases q : blockCost F 3 = 25
    · exact q
    have y4 := (charge p (i:=4) (by decide)).2.1 (q4.mp (by omega))
    have y5 := (charge p (i:=5) (by decide)).2.1 (q5.mp (by omega))
    have y6 := (charge p (i:=6) (by decide)).2.1 (q6.mp (by omega))
    omega
  have m := flowMid p
  have x := (midStep p).1
  have g := (ordinaryCost p (i:=3) (by decide) (by decide)).1
  rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at g
  have g2 := (charge p (i:=2) (by decide)).1
  have nf : ¬Funded F := by
    intro l
    exact n ((mid p l).2.2 (.inl (by unfold late at *;omega)))
  have d4 : delta F 4 = 1 := by
    have w4 : delta F 4 ≠ 0 := fun j => nf (automatic p (.inl j))
    omega
  have nv : ¬near F 4 := fun l => nf (automatic p (.inr ⟨d4,l⟩))
  obtain ⟨_,x4,q4,_⟩ := gainBound p (i:=4) (by decide)
  have w4 : gain F 4 ≠ 2 := fun j => nv (freeNear p (i:=4) (by decide) (by decide)
    (by decide) (by omega) (by omega) (q4.mp j))
  obtain ⟨_,x5,q5,_⟩ := gainBound p (i:=5) (by decide)
  obtain ⟨_,x6,q6,_⟩ := gainBound p (i:=6) (by decide)
  have y5 := (charge p (i:=5) (by decide)).2.1 (q5.mp (by omega))
  have y6 := (charge p (i:=6) (by decide)).2.1 (q6.mp (by omega))
  have a4 : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have := shape.five_hi
  exact ⟨p1,p2,by omega,by omega,by omega,p7,one,d4,un,nv,y,t,by omega⟩

theorem uniqueThirteen (p : Valid F) (h : totalCost F ≤ 88) (c : Joint.kept F.root ≤ 13) :
    Joint.kept F.root = 13 ∧
    positions.map (Joint.paid F.root) = [0,1,1,0,2,3,3,3] ∧
    positions.map (size F) = [10,10,10,14,9,8,7,7] := by
  obtain ⟨l,r,_⟩ := thirteen p h
  obtain ⟨a,b,d,e,f,g,o,q,_,_,x,y,z⟩ := rigidPayments p h (by omega)
  obtain ⟨u,v,_,m⟩ := balanced p h
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at m ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at m ⊢
  have hl := flowHead p
  have hm := flowMid p
  have j := (firstStep p).1
  have k := (midStep p).1
  have one := oneBill F
  have four := fourBill F
  have t1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have t4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have lo1 : unitCost F 1 + 0 + 4 = 14 + toll F 1 + late F 1 := flow p (i:=1) (by decide)
  have lo4 : unitCost F 4 + 0 + 4 = 14 + toll F 4 + late F 4 := flow p (i:=4) (by decide)
  have s := shape88 p h
  have w6 := s.six_lo
  have w7 := s.seven_lo
  simp [blockCost,unitCost] at x y z u v hl hm lo1 lo4 w6 w7
  simp only [List.cons.injEq,and_true];constructor
  · omega
  constructor <;> repeat' first | apply And.intro | omega

end
end MC.Cut.Strip.Bundle.Stage
