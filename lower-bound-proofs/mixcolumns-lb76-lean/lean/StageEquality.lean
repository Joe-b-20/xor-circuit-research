import StageShape
import StageTriple
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

/-- Equality with positions 2,5,6 removed leaves no payment on stripe six. -/
theorem tight256 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 7 ≤
      59 + Joint.paid F.root 5) :
    Joint.paid F.root 6 = 0 ∧ Joint.paid F.root 2 ≤ 1 ∧
    feeds (W F 7) ∧ delta F 1 = 1 ∧ ¬near F 1 := by
  have s := summary p
  have x0 := two p
  have x1 := five p
  have x2 := six p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).1
  have d := headTight p (by omega)
  exact ⟨cycleTight p (i:=7) (j:=6) (by decide) (by decide) (by decide) (by decide)
      (by decide) d.1 (by omega),middleTight p (by omega),d⟩

theorem emptyHigh (p : Valid F) (z : Joint.paid F.root 7 = 0) :
    late F 7 = 0 ∧ ¬feeds (W F 7) ∧ 2 ≤ toll F 0 := by
  have h := (firstStep p).2
  refine ⟨?_,?_,by omega⟩
  · by_cases e : late F 7 = 0
    · exact e
    have := (stepCharge p (i:=7) (by decide)).1 e;omega
  intro f;have := (charge p (i:=7) (by decide)).2.1 f;omega

/-- Tightness in the endpoint inequality rules out a price on stripe two
    unless the middle pair has a specific one-unit overrun. -/
theorem exactEnds (p : Valid F)
    (h : toll F 0 + delta F 1 + toll F 3 + delta F 4 +
      Joint.paid F.root 2 + Joint.paid F.root 7 ≤ 6 + late F 2 + late F 7) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 2 ≤ 1 ∧ delta F 1 = 0 ∧
      delta F 4 ≤ 1 ∧ (Joint.paid F.root 2 = 0 ∨ delta F 4 = 1 ∧ ¬near F 4) := by
  obtain ⟨a,b⟩ := endsTight p h
  obtain ⟨l,n,v⟩ := emptyHigh p a
  have m := (thirdStep p).2 n l
  have r := sparseCost p n
  obtain ⟨x,y,_⟩ := charge p (i:=2) (by decide)
  have e : delta F 4 ≤ 1 := by omega
  refine ⟨a,b,by omega,e,?_⟩
  by_cases k : Joint.paid F.root 2 = 0
  · exact .inl k
  have d : ¬Funded F := by
    intro f
    obtain ⟨_,_,g⟩ := mid p f
    have j := y (g (.inr ⟨l,by unfold late at *;omega⟩))
    omega
  have w : delta F 4 ≠ 0 := fun z => d (automatic p (.inl z))
  exact .inr ⟨by omega,fun q => d (automatic p (.inr ⟨by omega,q⟩))⟩

theorem tight267 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 ≤
      59 + Joint.paid F.root 6) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 2 = 0 ∧ near F 4 ∧
    delta F 1 = 0 ∧ delta F 4 ≤ 1 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have x2 := seven p
  have a := group267 p
  have u : near F 4 := freeStep p (i:=5) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by rw [show prev 5 = 4 by decide];omega)
    (by unfold late at a;omega)
  obtain ⟨v,_,w,r,d⟩ := exactEnds p (by omega)
  exact ⟨v,d.resolve_right (fun q => q.2 u),u,w,r⟩

theorem tight2567 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 ≤
      49 + Joint.paid F.root 5 + Joint.paid F.root 6) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 2 ≤ 1 ∧ delta F 1 = 0 ∧
      delta F 4 ≤ 1 ∧ (Joint.paid F.root 2 = 0 ∨ delta F 4 = 1 ∧ ¬near F 4) := by
  have s := summary p
  have x0 := two p
  have x1 := five p
  have x2 := six p
  have x3 := seven p
  exact exactEnds p (by omega)

/-- Clean tail up to and including stripe six. -/
def throughSix (F : Plan) :=
  Joint.margin F.root 4 + toll F 5 + toll F 6 + late F 6

theorem sixToFour (p : Valid F) (h : throughSix F = 0) : near F 4 := by
  unfold throughSix at h
  have m : near F 5 := freeStep p (i:=6) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega)
    (by rw [show prev 6 = 5 by decide];unfold toll at h;omega)
    (by unfold late at h;omega)
  exact preceding p (i:=5) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by rw [show prev 5 = 4 by decide];omega) (.inr m)

theorem sixBill (p : Valid F) :
    3 + late F 2 ≤ toll F 3 + delta F 4 + throughSix F + late F 7 := by
  obtain ⟨x,y⟩ := midStep p
  by_cases z : throughSix F + late F 7 = 0
  · have := y (sixToFour p (by omega)) (by omega);omega
  omega

theorem price7 (p : Valid F) :
    73 + leftSide F + toll F 3 + delta F 4 + throughSix F + Joint.paid F.root 7 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 +
        size F 5 + size F 6 + late F 7 := by
  have s := summary p
  have x := seven p
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  unfold leftSide throughSix;omega

theorem group7Extra (p : Valid F) :
    78 + (Joint.paid F.root 7 - late F 7) ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 +
        size F 5 + size F 6 := by
  have s := price7 p;have a := headStep p;have b := sixBill p
  by_cases e : late F 7 = 0
  · omega
  have := (stepCharge p (i:=7) (by decide)).1 e;omega

theorem tight7 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 +
      size F 5 + size F 6 ≤ 78) :
    Joint.paid F.root 7 = 0 ∧ feeds (W F 1) ∧ feeds (W F 2) ∧ delta F 1 = 0 := by
  have s := price7 p
  have a := headStep p
  have b := sixBill p
  have z : Joint.paid F.root 7 = 0 := by
    have r := group7Extra p
    by_cases e : 0 < Joint.paid F.root 7
    · have := (stepCharge p (i:=7) (by decide)).2.1 e;omega
    omega
  obtain ⟨l,n,v⟩ := emptyHigh p z
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  unfold leftSide at s a
  have x := (ordinaryCost p (i:=2) (by decide) (by decide)).1
  rw [show prev 2 = 1 by decide,restPrice,if_neg (by decide)] at x
  obtain ⟨_,x1,x2,_⟩ := tables (W F 1)
  have y := sparseCost p n
  obtain ⟨_,y1,y2,_⟩ := tables (W F 2)
  refine ⟨z,x2.mp (by omega),?_,by omega⟩
  by_cases f : Funded F
  · exact (mid p f).2.2 (.inr ⟨l,by unfold late at *;omega⟩)
  have g : delta F 4 ≠ 0 := fun d => f (automatic p (.inl d))
  by_cases r : X endB (W F 2) = 2
  · exact y2.mp r
  exact (f (automatic p (.inr ⟨by omega,sixToFour p (by omega)⟩))).elim

end
end MC.Cut.Strip.Bundle.Stage
