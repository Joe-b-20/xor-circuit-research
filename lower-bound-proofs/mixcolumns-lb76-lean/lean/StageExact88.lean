import StageLedger

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
open Classical
/-- Each half has an independent lower bound. This is stronger than
    the total-cost inequality because there is no transfer between halves. -/
theorem independent (p : Valid F) :
    32 ≤ blockCost F 0 + blockCost F 2 ∧
    56 ≤ blockCost F 3 + blockCost F 5 + blockCost F 6 + blockCost F 7 := by
  have h := flowHead p
  have m := flowMid p
  obtain ⟨x,y,z,w⟩ := flowLinks p
  have a := headStep p
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  unfold leftSide at a
  refine ⟨by omega,?_⟩
  obtain ⟨r,q⟩ := midStep p
  by_cases b : totalTail F + late F 7 = 0
  · have := q (cheapTail p (by omega) (by unfold late at b;omega)) (by omega)
    omega
  unfold totalTail at b;omega

theorem balanced (p : Valid F) (h : totalCost F ≤ 88) :
    blockCost F 0 + blockCost F 2 = 32 ∧
    blockCost F 3 + blockCost F 5 + blockCost F 6 + blockCost F 7 = 56 ∧
    totalCost F = 88 ∧ (positions.map (Joint.paid F.root)).sum = Joint.kept F.root := by
  obtain ⟨a,b⟩ := independent p
  have s := flowSum p
  refine ⟨by omega,by omega,by omega,?_⟩
  unfold totalCost at s h
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s h ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at s h ⊢
  simp [blockCost,unitCost] at a b s
  have c := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at c
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at c
  omega

structure Shape88 (F : Plan) : Prop where
  left_eq : blockCost F 0 + blockCost F 2 = 32
  right_eq : blockCost F 3 + blockCost F 5 + blockCost F 6 + blockCost F 7 = 56
  left_lo : 21 ≤ blockCost F 0
  left_hi : blockCost F 0 ≤ 22
  two_lo : 10 ≤ blockCost F 2
  two_hi : blockCost F 2 ≤ 11
  mid_lo : 25 ≤ blockCost F 3
  mid_hi : blockCost F 3 ≤ 26
  five_lo : 10 ≤ blockCost F 5
  five_hi : blockCost F 5 ≤ 11
  six_lo : 10 ≤ blockCost F 6
  six_hi : blockCost F 6 ≤ 11
  seven_lo : 10 ≤ blockCost F 7
  seven_hi : blockCost F 7 ≤ 11

theorem shape88 (p : Valid F) (h : totalCost F ≤ 88) : Shape88 F := by
  obtain ⟨a,b,_⟩ := balanced p h
  have u := (headCost p).1
  have v := (midCost p).1
  have w := (linkCost p (i:=2) (by decide)).1
  have x := (linkCost p (i:=5) (by decide)).1
  have y := (linkCost p (i:=6) (by decide)).1
  have z := (linkCost p (i:=7) (by decide)).1
  constructor <;> omega

theorem paidGains (p : Valid F) (h : totalCost F ≤ 88) :
    1 ≤ gain F 1 ∧ 1 ≤ gain F 4 ∧ 1 ≤ gain F 5 ∧ 1 ≤ gain F 6 ∧
    5 ≤ gain F 4 + gain F 5 + gain F 6 := by
  have s := shape88 p h
  have a : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have b : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have c : 12 ≤ blockCost F 6 + gain F 5 := (linkCost p (i:=6) (by decide)).2.1
  have d : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  cases s
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem tollShape (p : Valid F) (h : totalCost F ≤ 88) :
    leftSide F + late F 2 = 2 + late F 7 ∧
    toll F 3 + delta F 4 + totalTail F + late F 7 = 3 + late F 2 ∧
    totalTail F + late F 7 ≤ 1 ∧
    (totalTail F + late F 7 = 1 → ¬near F 4 ∨ late F 7 = 1) := by
  obtain ⟨a,b,_⟩ := balanced p h
  have l := flowHead p
  have m := flowMid p
  obtain ⟨x,y,z,w⟩ := flowLinks p
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have k := midStep p
  obtain ⟨r,q⟩ := k
  unfold leftSide totalTail
  refine ⟨by omega,by omega,by omega,?_⟩
  intro d;by_cases f : late F 7 = 0
  · exact .inl (fun t => by have := q t f;omega)
  exact .inr (by omega)

theorem freeNear (p : Valid F) (s : i ∈ positions) (a : dropHigh i) (b : ¬freePos i)
    (z : Joint.margin F.root i = 0) (v : late F i = 0) (f : feeds (W F i)) :
    near F i := by
  have d := exactMargin p s z
  rw [Joint.fee,if_pos a,if_neg b] at d
  apply Zones.finiteStep (W F i) (.inl d) (.inr ?_)
  have := (tables (W F i)).2.2.1.mpr f
  unfold late at v;omega

theorem priceLeft (p : Valid F) (h : totalCost F ≤ 88) :
    blockCost F 0 = 20 + gain F 1 ∧ blockCost F 2 + gain F 1 = 12 ∧
    4 ≤ Joint.paid F.root 1 + Joint.paid F.root 7 ∧ 0 < Joint.paid F.root 7 := by
  have s := shape88 p h
  obtain ⟨x,y,z,_⟩ := gainBound p (i:=1) (by decide)
  obtain ⟨r,u,_⟩ := charge p (i:=1) (by decide)
  change gain F 1 ≤ Joint.paid F.root 1 at r
  have a : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  obtain ⟨_,b,c⟩ := headCost p
  cases s
  have e : 0 < Joint.paid F.root 7 := by unfold allowance at c;split at c <;> omega
  by_cases d : blockCost F 0 = 21
  · obtain ⟨f,n,k,l⟩ := b d
    have q := (charge p (i:=7) (by decide)).2.1 f
    have t : gain F 1 ≠ 2 := fun eq => n (freeNear p (i:=1) (by decide) (by decide)
      (by decide) k l (z.mp eq))
    exact ⟨by omega,by omega,by omega,e⟩
  have j := u (z.mp (by omega))
  exact ⟨by omega,by omega,by omega,e⟩

theorem priceQuiet (p : Valid F) (h : totalCost F ≤ 88) (l : late F 7 = 0) :
    blockCost F 3 = 24 + gain F 4 ∧ blockCost F 5 + gain F 4 = 12 ∧
    blockCost F 6 = 10 ∧ blockCost F 7 = 10 ∧ feeds (W F 5) ∧ feeds (W F 6) := by
  have s := shape88 p h
  have m := flowMid p
  obtain ⟨q,v⟩ := midStep p
  obtain ⟨_,u,w,_⟩ := gainBound p (i:=4) (by decide)
  have a : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have b : 12 ≤ blockCost F 6 + gain F 5 := (linkCost p (i:=6) (by decide)).2.1
  have c : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  obtain ⟨_,b',e,_⟩ := gainBound p (i:=5) (by decide)
  obtain ⟨_,c',f,_⟩ := gainBound p (i:=6) (by decide)
  cases s
  have d : 26 ≤ blockCost F 3 + (2 - gain F 4) := by
    by_cases t : gain F 4 = 2
    · by_cases y : Joint.margin F.root 4 + late F 4 = 0
      · have := v (freeNear p (i:=4) (by decide) (by decide) (by decide)
          (by omega) (by omega) (w.mp t)) l;omega
      omega
    omega
  exact ⟨by omega,by omega,by omega,by omega,e.mp (by omega),f.mp (by omega)⟩

end
end MC.Cut.Strip.Bundle.Stage
