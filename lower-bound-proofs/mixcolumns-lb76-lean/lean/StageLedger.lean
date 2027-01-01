import HeadBound
import StageLast

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

/-- Partition the stage among its stripes, and charge stripes 1 and 4
    to the blocks containing their respective predecessor. -/
def unitCost (F : Plan) (i : Nat) := size F i + Joint.paid F.root i
def blockCost (F : Plan) (i : Nat) :=
  if i = 0 then unitCost F 0 + unitCost F 1 else
  if i = 3 then unitCost F 3 + unitCost F 4 else unitCost F i

def gain (F : Plan) (i : Nat) := X endB (W F i)
def allowance (p : Nat) := if p = 0 then 0 else if p < 3 then 1 else 2

theorem gainBound (p : Valid F) (m : i ∈ positions) :
    gain F i ≤ allowance (Joint.paid F.root i) ∧ gain F i ≤ 2 ∧
    (gain F i = 2 ↔ feeds (W F i)) ∧
    (gain F i = 0 ↔ Joint.paid F.root i = 0 ∨ W F i = 0) := by
  obtain ⟨_,a,b,c,_⟩ := tables (W F i)
  obtain ⟨u,v,_⟩ := charge p m
  unfold gain
  refine ⟨?_,a,b,⟨fun h => .inr (c.mp h),?_⟩⟩
  · unfold allowance
    by_cases g : X endB (W F i) = 2
    · have := v (b.mp g);split <;> first | omega | split <;> omega
    split <;> first | omega | split <;> omega
  rintro (h|h)
  · omega
  exact c.mpr h

theorem flow (p : Valid F) (m : i ∈ positions) :
    unitCost F i + restPrice F (prev i) + 4 = billAt i + toll F i + restPrice F i := by
  have q := Joint.pricePaid p.fr m
  have a := atLeast p m
  have e : feeAt (stage F.root) i + restPrice F i =
      Joint.fee (stage F.root) i + restPrice F (prev i) := by
    unfold feeAt Joint.fee restPrice late W
    by_cases f : freePos i <;> by_cases b : freePos (prev i) <;>
      simp only [f,b,if_pos,if_false,Bool.false_eq_true,(budgets _).2.2.1] <;> omega
  unfold toll Joint.margin delta unitCost
  omega

theorem flowHead (p : Valid F) :
    blockCost F 0 + late F 7 =
      20 + toll F 0 + delta F 1 + Joint.margin F.root 1 + late F 1 := by
  have x : unitCost F 0 + late F 7 + 4 = 14 + toll F 0 + 0 :=
    flow p (i:=0) (by decide)
  have y : unitCost F 1 + 0 + 4 = 14 + toll F 1 + late F 1 :=
    flow p (i:=1) (by decide)
  have z : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  change unitCost F 0 + unitCost F 1 + _ = _
  omega

theorem flowMid (p : Valid F) :
    blockCost F 3 + late F 2 =
      23 + toll F 3 + delta F 4 + Joint.margin F.root 4 + late F 4 := by
  have x : unitCost F 3 + late F 2 + 4 = 17 + toll F 3 + 0 :=
    flow p (i:=3) (by decide)
  have y : unitCost F 4 + 0 + 4 = 14 + toll F 4 + late F 4 :=
    flow p (i:=4) (by decide)
  have z : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  change unitCost F 3 + unitCost F 4 + _ = _
  omega

theorem flowLinks (p : Valid F) :
    blockCost F 2 + late F 1 + 4 = 14 + toll F 2 + late F 2 ∧
    blockCost F 5 + late F 4 + 4 = 14 + toll F 5 + late F 5 ∧
    blockCost F 6 + late F 5 + 4 = 14 + toll F 6 + late F 6 ∧
    blockCost F 7 + late F 6 + 4 = 14 + toll F 7 + late F 7 :=
  ⟨flow p (i:=2) (by decide),flow p (i:=5) (by decide),
    flow p (i:=6) (by decide),flow p (i:=7) (by decide)⟩

theorem flowSum (p : Valid F) :
    blockCost F 0 + blockCost F 2 + blockCost F 3 + blockCost F 5 +
      blockCost F 6 + blockCost F 7 ≤ totalCost F := by
  have s := Joint.paidSum p.fr
  unfold totalCost
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at s ⊢
  simp [blockCost,unitCost]
  omega

theorem linkCost (p : Valid F) (m : i ∈ [2,5,6,7]) :
    10 ≤ blockCost F i ∧ 12 ≤ blockCost F i + gain F (prev i) ∧
    (feeds (W F i) → 12 ≤ blockCost F i + X innerB (W F (prev i))) := by
  obtain ⟨h,b,u,v⟩ := (show ∀ i ∈ [2,5,6,7], i ∈ positions ∧ ¬dropHigh i ∧
      i ≠ 0 ∧ i ≠ 3 by native_decide) _ m
  have e : blockCost F i = size F i + Joint.paid F.root i := by
    rw [blockCost,if_neg u,if_neg v];rfl
  obtain ⟨x,y⟩ := position p h b
  have a : cost (W F i) ≤ Joint.paid F.root i := entryPrice p.fr h
  have g := (tables (W F (prev i))).2.1
  unfold gain;exact ⟨by omega,by omega,fun f => by have := y f;omega⟩


theorem headCost (p : Valid F) :
    21 ≤ blockCost F 0 ∧
    (blockCost F 0 = 21 → feeds (W F 7) ∧ ¬near F 1 ∧ Joint.margin F.root 1 = 0 ∧ late F 1 = 0) ∧
    23 ≤ blockCost F 0 + allowance (Joint.paid F.root 7) := by
  have h := flowHead p
  have a := (firstStep p).1
  have k (e : blockCost F 0 = 21) :
      feeds (W F 7) ∧ ¬near F 1 ∧ Joint.margin F.root 1 = 0 ∧ late F 1 = 0 := by
    obtain ⟨f,_,n⟩ := headTight p (by omega)
    exact ⟨f,n,by omega,by omega⟩
  refine ⟨by omega,k,?_⟩
  by_cases d : Joint.paid F.root 7 = 0
  · have := highEmptyStep p (Fold.Triad.Physical.boosted p) d
    have := (emptyHigh p d).1;omega
  by_cases e : blockCost F 0 = 21
  · have z := (charge p (i:=7) (by decide)).2.1 (k e).1
    rw [allowance,if_neg d,if_neg (by omega)];omega
  rw [allowance,if_neg d];split <;> omega

theorem midCost (p : Valid F) :
    25 ≤ blockCost F 3 ∧
    26 ≤ blockCost F 3 + gain F 2 ∧
    (¬feeds (W F 7) → late F 7 = 0 → 27 ≤ blockCost F 3 + gain F 2) := by
  have h := flowMid p
  have a := (midStep p).1
  obtain ⟨_,_,q,_⟩ := tables (W F 2)
  have u := (ordinaryCost p (i:=3) (by decide) (by decide)).1
  rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at u
  unfold gain
  by_cases d : delta F 4 = 0
  · obtain ⟨_,x,f⟩ := mid p (automatic p (.inl d))
    refine ⟨by omega,?_,?_⟩
    · by_cases e : toll F 3 + delta F 4 ≤ 2 + late F 2
      · have := q.mpr (f (.inl e));omega
      omega
    intro _ l
    by_cases e : toll F 3 + delta F 4 ≤ 3 + late F 2
    · have := q.mpr (f (.inr ⟨l,e⟩))
      have y : 3 + late F 2 ≤ toll F 3 + delta F 4 := x l;omega
    omega
  refine ⟨by omega,by omega,?_⟩
  intro n _;have := sparseCost p n;omega

/-- Bound using only the eight paid stage counts. The price includes
    the paid stages of the block itself. -/
def baseline (P : Nat → Nat) (i : Nat) : Nat :=
  if i = 0 then 23 - allowance (P 7) else
  if i = 3 then max 25 ((if P 7 < 3 then 27 else 26) - allowance (P 2))
  else 12 - allowance (P (prev i))

theorem minimumBlock (p : Valid F) (m : i ∈ [0,2,3,5,6,7]) :
    baseline (Joint.paid F.root) i ≤ blockCost F i := by
  unfold baseline
  by_cases h : i = 0
  · subst i;rw [if_pos rfl];have := (headCost p).2.2;omega
  rw [if_neg h]
  by_cases b : i = 3
  · subst i;rw [if_pos rfl]
    obtain ⟨a,u,l⟩ := midCost p
    have x := (gainBound p (i:=2) (by decide)).1
    split
    next e =>
      have n : ¬feeds (W F 7) := by intro v;have := (charge p (i:=7) (by decide)).2.1 v;omega
      have z : late F 7 = 0 := by
        by_cases y : late F 7 = 0
        · exact y
        have := (stepCharge p (i:=7) (by decide)).1 y;omega
      have := l n z;omega
    omega
  rw [if_neg b]
  have k : prev i ∈ positions := (show ∀ i ∈ [0,2,3,5,6,7], prev i ∈ positions by native_decide) _ m
  have y := (linkCost p (i:=i) (by simp at m ⊢;omega)).2.1
  have z := (gainBound p k).1;omega

end
end MC.Cut.Strip.Bundle.Stage
