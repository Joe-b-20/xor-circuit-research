import StageIntervals
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan}

theorem highTailTight (p : Valid F) (z : Joint.paid F.root 7 = 0)
    (h : toll F 3 + delta F 4 + throughSix F ≤ 3 + late F 2) : feeds (W F 2) := by
  obtain ⟨l,n,_⟩ := emptyHigh p z
  have t := sparseCost p n
  obtain ⟨_,a,b,_⟩ := tables (W F 2)
  by_cases f : Funded F
  · exact (mid p f).2.2 (.inr ⟨l,by unfold late at *;omega⟩)
  have d : delta F 4 ≠ 0 := fun e => f (automatic p (.inl e))
  by_cases e : X endB (W F 2) = 2
  · exact b.mp e
  exact (f (automatic p (.inr ⟨by omega,sixToFour p (by omega)⟩))).elim

theorem tight23456 (p : Valid F) (h :
    Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 5 + size F 6 ≤
      58 + Joint.paid F.root 0) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 1 = 0 ∧ feeds (W F 2) ∧ size F 2 ≤ 9 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x7 := seven p
  have h0 := linkTwo p
  have h1 := sixBill p
  unfold throughSix at h1
  have z : Joint.paid F.root 7 = 0 := by
    by_cases g : late F 7 = 0
    · omega
    have := (stepCharge p (i:=7) (by decide)).1 g;omega
  have l := (emptyHigh p z).1
  have t := highTailTight p z (by unfold throughSix;omega)
  have a := cycleTight p (i:=2) (j:=1) (by decide) (by decide) (by decide)
    (by decide) (by decide) t (by omega)
  have b := (charge p (i:=2) (by decide)).2.1 t
  have c := two p
  exact ⟨z,a,t,by omega⟩

theorem cross07 (p : Valid F) (h :
    Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 5 + size F 6 + 19 ≤
      F.root.length + Joint.paid F.root 0)
    (q : Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 6 + 29 ≤
      F.root.length + Joint.paid F.root 0 + Joint.paid F.root 1) :
    78 ≤ F.root.length := by
  apply Nat.le_of_not_gt;intro e
  have c := clean23456 p
  obtain ⟨_,a,_,d⟩ := tight23456 p (by omega)
  omega

theorem tight0156 (p : Valid F) (boost : HeadBound F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 6 ≤
      45 + Joint.paid F.root 2 + Joint.paid F.root 3) : feeds (W F 5) := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x7 := seven p
  have a := returnSeven p boost
  have b := (linkFive p).1
  have c := (ordinaryCost p (i:=6) (by decide) (by decide)).1
  rw [show prev 6 = 5 by decide,restPrice,if_neg (by decide)] at c
  obtain ⟨_,u,v,_⟩ := tables (W F 5)
  exact v.mp (by omega)

theorem cross37 (p : Valid F) (boost : HeadBound F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 6 + 32 ≤
      F.root.length + Joint.paid F.root 2 + Joint.paid F.root 3)
    (q : Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 6 + 32 ≤
      F.root.length + Joint.paid F.root 3 + Joint.paid F.root 4) :
    78 ≤ F.root.length := by
  apply Nat.le_of_not_gt;intro e
  have u := tight0156 p boost (by omega)
  have v := (charge p (i:=5) (by decide)).2.1 u
  have w := (charge p (i:=5) (by decide)).2.2.2.1 (by omega)
  have t := clean0126 p boost
  omega

theorem tight0157 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 7 ≤
      45 + Joint.paid F.root 2 + Joint.paid F.root 3) :
    Joint.paid F.root 6 = 0 ∧ feeds (W F 7) ∧ delta F 1 = 1 ∧ ¬near F 1 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x6 := six p
  have a := (firstStep p).1
  have b := (linkFive p).1
  have c := (cycleTail p).1
  have d := headTight p (by omega)
  exact ⟨cycleTight p (i:=7) (j:=6) (by decide) (by decide) (by decide)
    (by decide) (by decide) d.1 (by omega),d⟩

end
end MC.Cut.Strip.Bundle.Stage
