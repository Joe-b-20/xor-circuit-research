import Paid027
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

def leftCost (F : Plan) := blockCost F 0 + blockCost F 2
def rightCost (F : Plan) := blockCost F 3 + blockCost F 5 + blockCost F 6 + blockCost F 7

/-- The second-gain obstruction uses only the right half.
    There is no restriction on the cost of the left half. -/
theorem rightGain (p : Valid F) (h : rightCost F ≤ 56) :
    1 ≤ gain F 2 ∧ (¬feeds (W F 7) → feeds (W F 2)) := by
  have m := flowMid p
  have y := (flowLinks p).2
  obtain ⟨a,b,c⟩ := y
  have z := (midStep p).1
  have g : 56 ≤ rightCost F := (independent p).2
  unfold rightCost at g h
  have n : toll F 3 + delta F 4 + totalTail F + late F 7 = 3 + late F 2 := by
    unfold totalTail;omega
  have l : totalTail F + late F 7 ≤ 1 := by omega
  obtain ⟨_,_,g,_⟩ := gainBound p (i:=2) (by decide)
  have k (d : 2 + late F 2 ≤ toll F 3) : feeds (W F 2) := by
    by_cases z : totalTail F + late F 7 = 0
    · have w : near F 4 := cheapTail p (by omega) (by unfold late at z;omega)
      have f := automatic p (by
        by_cases v : delta F 4 = 0
        · exact .inl v
        exact .inr ⟨by omega,w⟩)
      exact (mid p f).2.2 (.inr ⟨by unfold late at *;omega,by unfold late at *;omega⟩)
    have f := automatic p (.inl (by omega))
    exact (mid p f).2.2 (.inl (by unfold late at *;omega))
  constructor
  · have a := (ordinaryCost p (i:=3) (by decide) (by decide)).1
    rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at a
    change 2 + late F 2 ≤ toll F 3 + 0 + gain F 2 at a
    apply Nat.le_of_not_gt;intro b
    have := g.mpr (k (by omega));omega
  intro w
  have a : 3 + late F 2 ≤ toll F 3 + gain F 2 := sparseCost p w
  by_cases v : gain F 2 = 2
  · exact g.mp v
  have := (gainBound p (i:=2) (by decide)).2.1;exact k (by omega)

/-- The deficit on each side is cumulative. -/
def leftDebt (F : Plan) := 3 - (allowance (Joint.paid F.root 7) + gain F 1)
def rightDebt (F : Plan) :=
  let s := gain F 4 + gain F 5 + gain F 6
  max (1 - gain F 2) (max (5 - s)
    ((if Joint.paid F.root 7 < 3 then 7 else 6) - (s + gain F 2)))

theorem regionalDebt (p : Valid F) :
    32 + leftDebt F ≤ leftCost F ∧ 56 + rightDebt F ≤ rightCost F ∧
    88 + leftDebt F + rightDebt F ≤ totalCost F := by
  obtain ⟨x,y⟩ := independent p
  have a := (headCost p).2.2
  have u : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have l : 32 + leftDebt F ≤ leftCost F := by unfold leftDebt leftCost;omega
  have m : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have n : 12 ≤ blockCost F 6 + gain F 5 := (linkCost p (i:=6) (by decide)).2.1
  have o : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  have r : 56 + rightDebt F ≤ rightCost F := by
    obtain ⟨b,c,d⟩ := midCost p
    have e : rightCost F ≤ 56 → 1 ≤ gain F 2 := fun h => (rightGain p h).1
    unfold rightDebt rightCost at *
    dsimp only
    split
    next v =>
      have not7 : ¬feeds (W F 7) := by intro t;have := (charge p (i:=7) (by decide)).2.1 t;omega
      have late7 : late F 7 = 0 := by
        apply Classical.byContradiction;intro j;have := (stepCharge p (i:=7) (by decide)).1 j;omega
      have := d not7 late7;omega
    omega
  have w := flowSum p
  refine ⟨l,r,?_⟩
  unfold leftCost at l;unfold rightCost at r;omega

theorem missingDebt (p : Valid F) :
    88 + (1 - gain F 1) + (1 - gain F 2) + (1 - Joint.paid F.root 7) ≤ totalCost F := by
  have h := (regionalDebt p).2.2
  have u := (gainBound p (i:=1) (by decide)).2.1
  unfold leftDebt rightDebt allowance at h
  dsimp only at h
  split at h
  · omega
  split at h <;> omega

theorem shortWithMissing (p : Valid F) (s : totalCost F ≤ 89)
    (k : gain F 1 = 0 ∨ gain F 2 = 0) :
    1 ≤ Joint.paid F.root 7 ∧
    ((gain F 1 = 0 ∧ 1 ≤ gain F 2 ∧ leftCost F = 33 ∧ rightCost F = 56 ∧
      blockCost F 0 = 21 ∧ blockCost F 2 = 12 ∧ feeds (W F 7)) ∨
     (gain F 2 = 0 ∧ 1 ≤ gain F 1 ∧ leftCost F = 32 ∧ rightCost F = 57)) := by
  obtain ⟨a,b,c⟩ := regionalDebt p
  have y := flowSum p
  have z : leftCost F + rightCost F ≤ 89 := by unfold leftCost rightCost;omega
  have t := missingDebt p
  have d : 1 ≤ Joint.paid F.root 7 := by omega
  refine ⟨d,?_⟩
  rcases k with k|k
  · have u : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
    have m := (headCost p).1
    have q : blockCost F 0 = 21 := by unfold leftCost at *;omega
    exact .inl ⟨k,by omega,by unfold leftCost at *;omega,by unfold leftCost at *;omega,
      q,by unfold leftCost at *;omega,((headCost p).2.1 q).1⟩
  have u : ¬rightCost F ≤ 56 := by intro h;have := (rightGain p h).1;omega
  exact .inr ⟨k,by omega,by omega,by omega⟩
#print axioms regionalDebt
end
end MC.Cut.Strip.Bundle.Stage
