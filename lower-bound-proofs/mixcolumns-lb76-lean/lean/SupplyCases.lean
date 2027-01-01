import SupplyWitness
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000
variable {G F : List Gate}
noncomputable section
open Classical

def tailCost (F : List Gate) := Joint.margin F 4 + toll F 5 + toll F 6 + toll F 7

theorem smallLeft (p : Valid F) (a : leftSide F = 1) :
    toll F 0 = 0 ∧ toll F 2 = 0 ∧ delta F 1 = 1 ∧ ¬near F 2 ∧ 0 < toll F 3 := by
  have b : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  unfold leftSide at a
  have l : delta F 1 = 1 := by
    by_cases v : delta F 1 = 0
    · have := leftBill p (by omega) (.inl v);omega
    omega
  have n : ¬near F 2 := by
    intro m
    have := leftBill p (by omega) (.inr (down1 p (by omega) (by omega) m))
    omega
  exact ⟨by omega, by omega,l,n,Nat.lt_of_not_ge fun h => n (atThree p (by omega) (by omega))⟩

theorem cheapSeven (p : Valid F) (a : leftSide F ≤ 2) (e : toll F 3 = 0) (z : toll F 7 = 0) :
    near F 7 := by
  by_cases y : toll F 0 = 0
  · exact atZero p y z
  have b : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  have b3 : toll F 3 = Joint.margin F 3 + delta F 3 := rfl
  unfold leftSide at a
  have q : delta F 1 = 0 ∨ near F 1 := by
    by_cases s : delta F 1 = 0
    · exact .inl s
    exact .inr (down1 p (by omega) (by omega) (atThree p e (by omega)))
  have k := leftBill p (by omega) q
  exact Zones.feedStep _ (ordinary p (i:=7) (by decide) (by decide) (by decide) z)
    (by omega) (highBasis p (by omega))

theorem tailFour (p : Valid F) (z : tailCost F = 0) (m : near F 7) : near F 4 := by
  unfold tailCost at z
  exact down4 p (by omega) (by omega) (by omega) (by omega) m

def Two (F : List Gate) :=
  delta F 4 = 2 ∧ near F 4 ∧ tailCost F = 0 ∧ near F 7 ∧
  ((leftSide F = 1 ∧ toll F 3 = 1 ∧ ¬near F 2) ∨ (leftSide F = 2 ∧ toll F 3 = 0))

def One (F : List Gate) :=
  delta F 4 = 1 ∧ ¬near F 4 ∧
  ((tailCost F = 1 ∧ ((leftSide F = 1 ∧ toll F 3 = 1 ∧ ¬near F 2) ∨
     (leftSide F = 2 ∧ toll F 3 = 0))) ∨
   (tailCost F = 0 ∧ ¬near F 7 ∧ 0 < toll F 0 ∧
     ((leftSide F = 2 ∧ toll F 3 = 1) ∨ (leftSide F = 3 ∧ toll F 3 = 0 ∧
      0 < L Kind.step (W F 7)))))

def Exceptional (F : List Gate) := ¬Funded F ∧ (One F ∨ Two F)

theorem classify87 (p : Valid F) (c : routedCost F = 87) : Exceptional F := by
  have s := tight p c
  have t : rightSide F = toll F 3 + delta F 4 + tailCost F := by
    unfold rightSide tailCost
    rw [show toll F 4 = Joint.margin F 4 + delta F 4 by rfl];omega
  have y : toll F 7 ≤ tailCost F := by unfold tailCost;omega
  have b : leftSide F = 1 → 0 < toll F 3 := fun h => (smallLeft p h).2.2.2.2
  have r : leftSide F = 1 → toll F 0 = 0 := fun h => (smallLeft p h).1
  have n : leftSide F = 1 → ¬near F 2 := fun h => (smallLeft p h).2.2.2.1
  have v : leftSide F + toll F 3 = 2 →
      ((leftSide F = 1 ∧ toll F 3 = 1 ∧ ¬near F 2) ∨ (leftSide F = 2 ∧ toll F 3 = 0)) := by
    intro l
    unfold Split at s
    by_cases w : leftSide F = 1
    · exact .inl ⟨w,by omega,n w⟩
    exact .inr ⟨by omega,by omega⟩
  have tot : leftSide F + toll F 3 + delta F 4 + tailCost F = 4 ∧
      2 ≤ leftSide F + toll F 3 := by unfold Split at s;omega
  obtain ⟨k,d⟩ := tightFailure p c
  refine ⟨k,?_⟩
  rcases d with ⟨d,off⟩|d
  · left
    refine ⟨d,off,?_⟩
    by_cases e : tailCost F = 1
    · exact .inl ⟨e,v (by omega)⟩
    have m : ¬near F 7 := fun h => off (tailFour p (by omega) h)
    have a : 0 < toll F 0 := Nat.lt_of_not_ge fun h => m (atZero p (by omega) (by omega))
    refine .inr ⟨by omega,m,a,?_⟩
    by_cases j : leftSide F = 2
    · exact .inl ⟨j,by omega⟩
    unfold Split at s
    have k3 : toll F 3 = Joint.margin F 3 + delta F 3 := rfl
    refine .inr ⟨by omega,by omega,Nat.lt_of_not_ge fun l => ?_⟩
    exact m (Zones.feedStep _ (ordinary p (i:=7) (by decide) (by decide) (by decide)
      (by omega)) (by omega) (highBasis p (by omega)))
  have q := v (by omega)
  have m : near F 7 := by
    rcases q with h|h
    · exact atZero p (r h.1) (by omega)
    exact cheapSeven p (by omega) h.2 (by omega)
  exact .inr ⟨d,tailFour p (by omega) m,by omega,m,q⟩

theorem exactChoice (p : Valid F) (c : routedCost F = 87) :
    ¬Funded F ∧ delta F 4 = (if near F 4 then 2 else 1) := by
  obtain ⟨k,h⟩ := classify87 p c
  refine ⟨k,?_⟩
  rcases h with m|m
  · rw [if_neg m.2.1,m.1]
  rw [if_pos m.2.1,m.1]
#print axioms classify87
end
end MC.Cut.Strip.Routes
