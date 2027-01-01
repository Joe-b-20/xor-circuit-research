import RouteChain
import RouteBasis
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
open Zones (feedStep)
def leftSide (F : List Gate) := toll F 0 + toll F 1 + toll F 2
def rightSide (F : List Gate) := toll F 3 + toll F 4 + toll F 5 + toll F 6 + toll F 7

theorem atZero (p : Valid F) (a : toll F 0 = 0) (b : toll F 7 = 0) : near F 7 :=
  preceding p (i:=0) (by decide) (by decide) (by decide) (by decide) a
    (by rw [show prev 0 = 7 by decide];unfold toll at b;omega) (.inl (by decide))

theorem atThree (p : Valid F) (a : toll F 3 = 0) (b : toll F 2 = 0) : near F 2 :=
  preceding p (i:=3) (by decide) (by decide) (by decide) (by decide) a
    (by rw [show prev 3 = 2 by decide];unfold toll at b;omega) (.inl (by decide))

theorem firstSmall (p : Valid F) (a : leftSide F ≤ 1) : 3 ≤ rightSide F := by
  apply Nat.le_of_not_gt;intro b
  unfold leftSide at a
  unfold rightSide at b
  have h1 : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  have h4 : toll F 4 = Joint.margin F 4 + delta F 4 := rfl
  have l : delta F 1 = 1 := by
    by_cases v : delta F 1 = 0
    · have := leftBill p (by omega) (.inl v);omega
    omega
  have off : ¬near F 2 := by
    intro m
    have t := down1 p (by omega) (by omega) m
    have := leftBill p (by omega) (.inr t);omega
  have pos : 0 < toll F 3 := Nat.lt_of_not_ge fun s =>
    off (atThree p (by omega) (by omega))
  have r : delta F 4 = 0 ∨ near F 4 := by
    by_cases v : delta F 4 = 0
    · exact .inl v
    exact .inr (down4 p (by omega) (by omega) (by omega) (by omega) (atZero p (by omega) (by omega)))
  have q := rightBill p (by omega) r
  have y := triple p
  exact off (feedStep _ (ordinary p (i:=2) (by decide) (by decide) (by decide) (by omega))
    (by omega) (lowBasis p (exactMiddle p (by omega) r (by omega)) (by omega)))

theorem secondSmall (p : Valid F) (a : rightSide F ≤ 1) : 3 ≤ leftSide F := by
  apply Nat.le_of_not_gt;intro b
  unfold rightSide at a
  unfold leftSide at b
  have h1 : toll F 1 = Joint.margin F 1 + delta F 1 := rfl
  have h4 : toll F 4 = Joint.margin F 4 + delta F 4 := rfl
  have y := triple p
  have l : delta F 4 = 1 := by
    by_cases v : delta F 4 = 0
    · have := rightBill p (by omega) (.inl v);omega
    omega
  have off : ¬near F 7 := by
    intro m
    have t := down4 p (by omega) (by omega) (by omega) (by omega) m
    have := rightBill p (by omega) (.inr t);omega
  have pos : 0 < toll F 0 := Nat.lt_of_not_ge fun s =>
    off (atZero p (by omega) (by omega))
  have r : delta F 1 = 0 ∨ near F 1 := by
    by_cases v : delta F 1 = 0
    · exact .inl v
    exact .inr (down1 p (by omega) (by omega) (atThree p (by omega) (by omega)))
  have q := leftBill p (by omega) r
  have e : toll F 3 = Joint.margin F 3 + delta F 3 := rfl
  exact off (feedStep _ (ordinary p (i:=7) (by decide) (by decide) (by decide) (by omega))
    (by omega) (highBasis p (by omega)))

theorem splitBound (p : Valid F) : 83 + leftSide F + rightSide F ≤ kept F + (positions.map (size F)).sum := by
  have h := sumToll p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at h ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h ⊢
  unfold leftSide rightSide;omega

theorem sidePositive (p : Valid F) : 1 ≤ leftSide F ∧ 1 ≤ rightSide F := by

  have t := triple p
  constructor
  · by_cases z : delta F 1 = 0
    · have h := leftBill p (by omega) (.inl z);unfold leftSide toll at *;omega
    unfold leftSide toll;omega
  by_cases z : delta F 4 = 0
  · have h := rightBill p (by omega) (.inl z);unfold rightSide toll at *;omega
  unfold rightSide toll;omega

/-- Cost of the eight output groups using ordinary ancestry. -/
def routedCost (F : List Gate) := kept F + (positions.map (size F)).sum

theorem route87 (p : Valid F) : 87 ≤ routedCost F := by
  have a := firstSmall p
  have b := secondSmall p
  have l := splitBound p
  have t := sidePositive p
  unfold routedCost;omega
#print axioms MC.Cut.Strip.Routes.route87

end
end MC.Cut.Strip.Routes
