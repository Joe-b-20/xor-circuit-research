import StageAdjacent
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- Price left after the best possible prepayment for the following column. -/
def spare (F : Plan) (i : Nat) := Joint.paid F.root i - X endB (W F i)

theorem charge (p : Valid F) (m : i ∈ positions) :
    X endB (W F i) ≤ Joint.paid F.root i ∧
    (feeds (W F i) → 3 ≤ Joint.paid F.root i) ∧
    (late F i ≠ 0 → 2 ≤ Joint.paid F.root i) ∧
    (2 ≤ Joint.paid F.root i → 1 ≤ spare F i) ∧
    Joint.paid F.root i ≤ 2 + spare F i := by
  have d : cost (W F i) ≤ Joint.paid F.root i := entryPrice p.fr m
  obtain ⟨a,_,f,_,_,l⟩ := stagePoints F i
  obtain ⟨_,b,c,_,_,_⟩ := tables (W F i)
  have v : X endB (W F i) ≤ Joint.paid F.root i :=
    Nat.le_trans ((show ∀ d : Dict, X endB d ≤ cost d by native_decide) _) d
  have h (s : feeds (W F i)) : 3 ≤ Joint.paid F.root i := by have := f.mpr s;omega
  refine ⟨v,h,fun n => by have := l n;omega,?_,by unfold spare;omega⟩
  intro s;unfold spare
  by_cases q : X endB (W F i) = 2
  · have := h (c.mp q);omega
  omega

theorem firstStep (p : Valid F) :
    1 + late F 7 ≤ toll F 0 + delta F 1 ∧
    2 + late F 7 ≤ toll F 0 + Joint.paid F.root 7 := by
  have h := (ordinaryCost p (i:=0) (by decide) (by decide)).1
  rw [show prev 0 = 7 by decide,restPrice,if_pos (by decide)] at h
  have a := (tables (W F 7)).2.1
  have b := (charge p (i:=7) (by decide)).1
  refine ⟨?_,by omega⟩
  by_cases low : delta F 1 = 0
  · have := leftBill p (by omega) (.inl low);unfold late at *;omega
  omega

theorem thirdStep (p : Valid F) :
    3 + late F 2 ≤ toll F 3 + delta F 4 + Joint.paid F.root 2 ∧
    (¬feeds (W F 7) → late F 7 = 0 →
      4 + late F 2 ≤ toll F 3 + delta F 4 + Joint.paid F.root 2) := by
  obtain ⟨v,h,_⟩ := charge p (i:=2) (by decide)
  by_cases z : delta F 4 = 0
  · obtain ⟨a,b,c⟩ := mid p (automatic p (.inl z))
    unfold late
    constructor
    · by_cases e : toll F 3 ≤ 2 + L Kind.step (W F 2)
      · have := h (c (.inl (by omega)));omega
      omega
    intro _ q
    have k := b q
    by_cases e : toll F 3 ≤ 3 + L Kind.step (W F 2)
    · have := h (c (.inr ⟨q,by omega⟩));omega
    omega
  have t := (ordinaryCost p (i:=3) (by decide) (by decide)).1
  rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at t
  refine ⟨by omega,?_⟩
  intro n _;have := sparseCost p n;omega

theorem ends (p : Valid F) :
    6 + late F 2 + late F 7 ≤ toll F 0 + delta F 1 + toll F 3 + delta F 4 +
      Joint.paid F.root 2 + Joint.paid F.root 7 := by
  obtain ⟨a,b⟩ := firstStep p
  obtain ⟨c,d⟩ := thirdStep p
  obtain ⟨_,u,v,_⟩ := charge p (i:=7) (by decide)
  by_cases n : feeds (W F 7)
  · have := u n;omega
  by_cases l : late F 7 = 0
  · have := d n l;omega
  have := v l;omega

theorem cycleTail (p : Valid F) :
    2 + late F 6 + spare F 6 ≤ toll F 7 + Joint.paid F.root 6 + late F 7 ∧
    2 + late F 5 + spare F 5 ≤ toll F 6 + Joint.paid F.root 5 + late F 6 ∧
    2 + late F 5 + spare F 5 ≤ toll F 6 + Joint.paid F.root 5 + toll F 7 + late F 7 := by
  have u := (ordinaryCost p (i:=6) (by decide) (by decide)).1
  have v := (ordinaryCost p (i:=7) (by decide) (by decide)).1
  rw [show prev 6 = 5 by decide,restPrice,if_neg (by decide)] at u
  rw [show prev 7 = 6 by decide,restPrice,if_neg (by decide)] at v
  have e := (tables (W F 6)).2.1
  have f := (charge p (i:=5) (by decide)).1
  have g := (charge p (i:=6) (by decide)).1
  unfold spare;exact ⟨by omega,by omega,by omega⟩

theorem two (p : Valid F) :
    size F 2 + Joint.paid F.root 2 + late F 1 ≤ 10 + toll F 2 + late F 2 :=
  replace p (i:=2) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem summary (p : Valid F) :
    83 + toll F 0 + delta F 1 + Joint.margin F.root 1 + toll F 2 +
        toll F 3 + delta F 4 + Joint.margin F.root 4 + toll F 5 + toll F 6 + toll F 7 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 +
        size F 4 + size F 5 + size F 6 + size F 7 := by
  have s := splitBound p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at s
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,rightSide,leftSide] at s
  have e : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have d : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  omega

theorem group2 (p : Valid F) :
    77 + Joint.margin F.root 1 + late F 1 + Joint.margin F.root 4 + late F 7 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 6 + size F 7 := by
  have s := summary p
  have x0 := two p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  omega

theorem group5 (p : Valid F) :
    79 + Joint.margin F.root 4 + late F 4 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 6 + size F 7 := by
  have s := summary p
  have x0 := five p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  have c := (cycleTail p).2.2
  omega

theorem group6 (p : Valid F) :
    79 + Joint.margin F.root 4 + late F 5 + spare F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 + size F 7 := by
  have s := summary p
  have x0 := six p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  have c := (cycleTail p).1
  omega

theorem group7 (p : Valid F) :
    77 + Joint.margin F.root 4 + late F 6 + Joint.paid F.root 7 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 + size F 6 := by
  have s := summary p
  have x0 := seven p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  omega

theorem group25 (p : Valid F) :
    69 + Joint.margin F.root 1 + late F 1 + Joint.margin F.root 4 + late F 4 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 6 + size F 7 := by
  have s := summary p
  have x0 := two p
  have x1 := five p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).2.2
  omega

theorem group26 (p : Valid F) :
    69 + Joint.margin F.root 1 + late F 1 + Joint.margin F.root 4 + late F 5 + spare F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 7 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).1
  omega

theorem group27 (p : Valid F) :
    69 + Joint.margin F.root 1 + late F 1 + Joint.margin F.root 4 + late F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 6 := by
  have s := summary p
  have x0 := two p
  have x1 := seven p
  have a := ends p
  omega

theorem group57 (p : Valid F) :
    69 + Joint.margin F.root 4 + late F 4 + Joint.paid F.root 7 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 6 := by
  have s := summary p
  have x0 := five p
  have x1 := seven p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  have c := (cycleTail p).2.1
  omega

theorem group56Extra (p : Valid F) :
    69 + Joint.margin F.root 4 + late F 4 + Joint.paid F.root 5 + spare F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 := by
  have s := summary p
  have x0 := five p
  have x1 := six p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  have c := (cycleTail p).1
  omega

theorem group67Extra (p : Valid F) :
    67 + Joint.margin F.root 4 + late F 5 + Joint.paid F.root 6 + Joint.paid F.root 7 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 := by
  have s := summary p
  have x0 := six p
  have x1 := seven p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  omega


end
end MC.Cut.Strip.Bundle.Stage
