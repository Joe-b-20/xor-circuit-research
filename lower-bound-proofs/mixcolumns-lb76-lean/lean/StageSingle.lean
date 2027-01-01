import StageEquality
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan}

theorem middleTail (p : Valid F) (u : Nat) (m : u = 0 → late F 7 = 0 → near F 4) :
    4 + late F 2 ≤ toll F 3 + delta F 4 + Joint.paid F.root 2 + u + late F 7 := by
  have b := (thirdStep p).1
  by_cases z : u + late F 7 = 0
  · have a := (ordinaryCost p (i:=3) (by decide) (by decide)).1
    rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at a
    obtain ⟨v,y,_⟩ := charge p (i:=2) (by decide)
    by_cases d : 2 ≤ delta F 4
    · omega
    have f : Funded F := by
      by_cases e : delta F 4 = 0
      · exact automatic p (.inl e)
      exact automatic p (.inr ⟨by omega,m (by omega) (by omega)⟩)
    obtain ⟨_,x,r⟩ := mid p f
    have l : L Kind.step (W F 7) = 0 := by unfold late at z;omega
    have n := x l
    unfold late at *
    by_cases e : toll F 3 + delta F 4 ≤ 3 + L Kind.step (W F 2)
    · have := y (r (.inr ⟨l,e⟩));omega
    omega
  omega

theorem group2Extra (p : Valid F) :
    78 + Joint.margin F.root 1 + late F 1 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 6 + size F 7 := by
  have s := summary p
  have x0 := two p
  have a := (firstStep p).1
  have b := middleTail p (totalTail F) (cheapTail p)
  unfold totalTail at b;omega

theorem tight26Late (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 7 ≤ 69) :
    0 < late F 7 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have a := (firstStep p).1
  have b := middleTail p (Joint.margin F.root 4 + toll F 5 + late F 5) (by
    intro z _
    exact freeStep p (i:=5) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by omega) (by rw [show prev 5 = 4 by decide];omega)
      (by unfold late at z;omega))
  have c := (cycleTail p).1
  omega

theorem tight5 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 6 + size F 7 ≤ 79) :
    Joint.paid F.root 5 = 0 ∧ feeds (W F 6) := by
  have s := summary p
  have x0 := five p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  exact cycleTightPair p (by omega)

theorem both256 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 7 + 19 ≤
      F.root.length + Joint.paid F.root 5)
    (q : Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + 29 ≤
      F.root.length + Joint.paid F.root 5 + Joint.paid F.root 6) : 79 ≤ F.root.length := by
  apply Nat.le_of_not_gt;intro e
  have a := (tight256 p (by omega)).2.2.1
  have b := (tight2567 p (by omega)).1
  exact (emptyHigh p b).2.1 a

/-- A separate local certificate for the two-stripe head. -/
def HeadBound (F : Plan) := Joint.paid F.root 7 = 0 → delta F 1 = 0 → 3 ≤ toll F 0

theorem strongerEnds (p : Valid F) (boost : HeadBound F) :
    7 + late F 2 + late F 7 ≤ toll F 0 + delta F 1 + toll F 3 + delta F 4 +
      Joint.paid F.root 2 + Joint.paid F.root 7 := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨z,_,d,_⟩ := exactEnds p (by omega)
  obtain ⟨l,n,_⟩ := emptyHigh p z
  have := boost z d
  have := (thirdStep p).2 n l;omega

theorem group267Strong (p : Valid F) (boost : HeadBound F) :
    60 + Joint.paid F.root 6 + Joint.margin F.root 1 + late F 1 +
      Joint.margin F.root 4 + toll F 5 + late F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have x2 := seven p
  have a := strongerEnds p boost
  omega

theorem group2567Strong (p : Valid F) (boost : HeadBound F) :
    50 + Joint.paid F.root 5 + Joint.paid F.root 6 + Joint.margin F.root 1 + late F 1 +
      Joint.margin F.root 4 + late F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 := by
  have s := group267Strong p boost
  have x := five p;omega

theorem group27Strong (p : Valid F) (boost : HeadBound F) :
    70 + Joint.margin F.root 1 + late F 1 + throughSix F ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 6 := by
  have s := summary p
  have x0 := two p
  have x1 := seven p
  have a := strongerEnds p boost
  unfold throughSix;omega

theorem group7Strong (p : Valid F) (boost : HeadBound F) :
    79 ≤ Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 + size F 6 := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨z,_,_,d⟩ := tight7 p (by omega)
  have s := price7 p
  have b := sixBill p
  have l := (emptyHigh p z).1
  have := boost z d
  unfold leftSide at s;omega

theorem group57Strong (p : Valid F) (boost : HeadBound F) :
    70 ≤ Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 6 := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨z,_,_,_,d,_⟩ := tight57 p (by omega)
  have s := summary p
  have x0 := five p
  have x1 := seven p
  have c := (cycleTail p).2.1
  have b := (midStep p).1
  have l := (emptyHigh p z).1
  have := boost z d
  omega

end
end MC.Cut.Strip.Bundle.Stage
