import StageSubset
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- A late step price is small compared with the number of entries. -/
theorem stepTables : ∀ d : Dict,
    (L Kind.step d ≠ 0 → 2 + L Kind.step d ≤ cost d) ∧
    (L Kind.step d = 0 ∨ 3 ≤ cost d) ∧
    L Kind.first d ≤ 6 ∧ L Kind.diag d ≤ 5 := by native_decide

theorem stepCharge (p : Valid F) (m : i ∈ positions) :
    (late F i ≠ 0 → 2 + late F i ≤ Joint.paid F.root i) ∧
    (0 < Joint.paid F.root i → 1 ≤ Joint.paid F.root i - late F i) ∧
    (2 ≤ Joint.paid F.root i → 2 ≤ Joint.paid F.root i - late F i) := by
  have h : cost (W F i) ≤ Joint.paid F.root i := entryPrice p.fr m
  have l (z : late F i ≠ 0) : 2 + late F i ≤ Joint.paid F.root i :=
    Nat.le_trans ((stepTables _).1 z) h
  refine ⟨l,?_⟩
  by_cases z : late F i = 0
  · exact ⟨by omega,by omega⟩
  have := l z;exact ⟨by omega,by omega⟩

theorem headTight (p : Valid F) (k : toll F 0 + delta F 1 ≤ 1 + late F 7) :
    feeds (W F 7) ∧ delta F 1 = 1 ∧ ¬near F 1 := by
  have h := (ordinaryCost p (i:=0) (by decide) (by decide)).1
  rw [show prev 0 = 7 by decide,restPrice,if_pos (by decide)] at h
  obtain ⟨_,a,b,_⟩ := tables (W F 7)
  have n : delta F 1 ≠ 0 := by
    intro z;have := leftBill p (by omega) (.inl z);unfold late at *;omega
  refine ⟨b.mp (by omega),by omega,?_⟩
  intro z;have := leftBill p (by omega) (.inr z);unfold late at *;omega

theorem middleTight (p : Valid F)
    (k : toll F 3 + delta F 4 + Joint.paid F.root 2 ≤ 3 + late F 2) :
    Joint.paid F.root 2 ≤ 1 := by
  have := (midStep p).1;omega

theorem endsTight (p : Valid F)
    (k : toll F 0 + delta F 1 + toll F 3 + delta F 4 +
      Joint.paid F.root 2 + Joint.paid F.root 7 ≤ 6 + late F 2 + late F 7) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 2 ≤ 1 := by
  obtain ⟨a,b⟩ := firstStep p
  obtain ⟨c,d⟩ := thirdStep p
  obtain ⟨_,u,_⟩ := charge p (i:=7) (by decide)
  have l : late F 7 = 0 := by
    by_cases z : late F 7 = 0
    · exact z
    have := (stepCharge p (i:=7) (by decide)).1 z;omega
  have n : ¬feeds (W F 7) := by intro q;have := u q;omega
  have m := d n l
  have z : delta F 1 = 0 := by omega
  have w := leftBill p (by omega) (.inl z)
  change 2 + late F 7 ≤ toll F 0 + delta F 1 at w
  refine ⟨by omega,?_⟩
  obtain ⟨_,h,_,r,_⟩ := charge p (i:=2) (by decide)
  by_cases v : delta F 4 = 0
  · obtain ⟨_,x,y⟩ := mid p (automatic p (.inl v))
    have j := x l
    change 3 + late F 2 ≤ toll F 3 + delta F 4 at j
    omega
  have g := sparseCost p n
  by_cases e : 2 ≤ Joint.paid F.root 2
  · have q := r e;unfold spare at q;omega
  omega

theorem cycleTight (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i)
    (b : ¬freePos i) (v : prev i = j) (s : j ∈ positions) (feed : feeds (W F i))
    (u : toll F i + Joint.paid F.root j + late F i ≤ 2 + late F j) :
    Joint.paid F.root j = 0 := by
  obtain ⟨x,y⟩ := ordinaryCost p m a
  rw [v,restPrice,if_neg b] at x y
  have z := (charge p s).2.2.2.1
  have q : Joint.paid F.root j ≤ 1 := by
    by_cases e : 2 ≤ Joint.paid F.root j
    · have r := z e;unfold spare at r;omega
    omega
  have c : cost (W F j) ≤ Joint.paid F.root j := entryPrice p.fr s
  obtain ⟨d,_,_,_,h,_⟩ := stagePoints F j
  have l := h (by omega)
  have t := y feed;omega

theorem cycleTightPair (p : Valid F)
    (u : toll F 6 + Joint.paid F.root 5 + toll F 7 + late F 7 ≤ 2 + late F 5) :
    Joint.paid F.root 5 = 0 ∧ feeds (W F 6) := by
  have v := (ordinaryCost p (i:=7) (by decide) (by decide)).1
  rw [show prev 7 = 6 by decide,restPrice,if_neg (by decide)] at v
  obtain ⟨_,a,b,_⟩ := tables (W F 6)
  have c := (cycleTail p).2.1
  have g : feeds (W F 6) := b.mp (by omega)
  exact ⟨cycleTight p (i:=6) (j:=5) (by decide) (by decide) (by decide) (by decide)
      (by decide) g (by omega),g⟩

theorem tight25 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 6 + size F 7 ≤ 69) :
    Joint.paid F.root 5 = 0 ∧ Joint.paid F.root 2 ≤ 1 ∧
    feeds (W F 6) ∧ feeds (W F 7) ∧ delta F 1 = 1 ∧ ¬near F 1 := by
  have s := summary p
  have x0 := two p
  have x1 := five p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).2.2
  obtain ⟨t,u⟩ := cycleTightPair p (by omega)
  exact ⟨t,middleTight p (by omega),u,headTight p (by omega)⟩

theorem tight26 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 7 ≤ 69) :
    Joint.paid F.root 6 = 0 ∧ Joint.paid F.root 2 ≤ 1 ∧
    feeds (W F 7) ∧ delta F 1 = 1 ∧ ¬near F 1 := by
  have s := summary p
  have x0 := two p
  have x1 := six p
  have a := (firstStep p).1
  have b := (thirdStep p).1
  have c := (cycleTail p).1
  have d := headTight p (by omega)
  exact ⟨cycleTight p (i:=7) (j:=6) (by decide) (by decide) (by decide) (by decide)
      (by decide) d.1 (by omega),middleTight p (by omega),d⟩

theorem tight27 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 3 + size F 4 + size F 5 + size F 6 ≤ 69) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 2 ≤ 1 := by
  have s := summary p
  have x0 := two p
  have x1 := seven p
  exact endsTight p (by omega)

/-- With no stage wires on stripe seven, a tight five-column
    prefix fixes the first and second budgets. -/
theorem shortPrefix (p : Valid F) (z : Joint.paid F.root 7 = 0)
    (q : leftSide F + toll F 3 + delta F 4 ≤ 4) :
    feeds (W F 1) ∧ feeds (W F 2) ∧ delta F 1 = 0 ∧ delta F 4 = 1 ∧ ¬near F 4 := by
  have v : late F 7 = 0 := by
    by_cases e : late F 7 = 0
    · exact e
    have := (stepCharge p (i:=7) (by decide)).1 e;omega
  have n : ¬feeds (W F 7) := by
    intro f;have := (charge p (i:=7) (by decide)).2.1 f;omega
  have a := (firstStep p).2
  obtain ⟨b,c⟩ := midStep p
  unfold leftSide at q
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have x := (ordinaryCost p (i:=2) (by decide) (by decide)).1
  rw [show prev 2 = 1 by decide,restPrice,if_neg (by decide)] at x
  obtain ⟨_,x1,x2,_⟩ := tables (W F 1)
  have y := sparseCost p n
  obtain ⟨_,y1,y2,_⟩ := tables (W F 2)
  have u : ¬near F 4 := by intro g;have := c g v;omega
  have w : delta F 4 ≠ 0 := by
    intro r;have l := (mid p (automatic p (.inl r))).2.1 v
    change 3 + late F 2 ≤ toll F 3 + delta F 4 at l;omega
  exact ⟨x2.mp (by omega),y2.mp (by omega),by omega,by omega,u⟩

theorem tight57 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 6 ≤ 69) :
    Joint.paid F.root 7 = 0 ∧ Joint.paid F.root 5 ≤ 1 ∧
    feeds (W F 1) ∧ feeds (W F 2) ∧ delta F 1 = 0 ∧ delta F 4 = 1 ∧ ¬near F 4 := by
  have r := group57 p
  have w : Joint.paid F.root 5 ≤ 1 := by
    by_cases e : 2 ≤ Joint.paid F.root 5
    · have := (charge p (i:=5) (by decide)).2.2.2.1 e;omega
    omega
  have s := summary p
  have x0 := five p
  have x1 := seven p
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have c := (cycleTail p).2.1
  have l : late F 7 = 0 := by
    by_cases z : late F 7 = 0
    · exact z
    have := (stepCharge p (i:=7) (by decide)).1 z;omega
  exact ⟨by omega,w,shortPrefix p (by omega) (by unfold leftSide;omega)⟩

theorem tight56 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 7 ≤
      69 + Joint.paid F.root 5) :
    Joint.paid F.root 6 ≤ 1 ∧ (feeds (W F 7) → Joint.paid F.root 6 = 0) ∧
    Joint.margin F.root 4 = 0 ∧ late F 4 = 0 := by
  have r := group56Extra p
  have w : Joint.paid F.root 6 ≤ 1 := by
    by_cases e : 2 ≤ Joint.paid F.root 6
    · have := (charge p (i:=6) (by decide)).2.2.2.1 e;omega
    omega
  have s := summary p
  have x0 := five p
  have x1 := six p
  have a := headStep p
  unfold leftSide at a
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have b := (midStep p).1
  refine ⟨w,?_,by omega,by omega⟩
  intro f
  exact cycleTight p (i:=7) (j:=6) (by decide) (by decide) (by decide) (by decide)
    (by decide) f (by omega)

theorem tight67 (p : Valid F) (h :
    Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 3 + size F 4 + size F 5 ≤
      68 + Joint.paid F.root 6) : Joint.paid F.root 7 = 0 := by
  have r := group67 p
  by_cases e : 0 < Joint.paid F.root 7
  · have := (stepCharge p (i:=7) (by decide)).2.1 e;omega
  omega

end
end MC.Cut.Strip.Bundle.Stage
