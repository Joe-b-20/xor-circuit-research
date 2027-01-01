import StageBoost
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}
/-- Local invoices for the two coupled pairs of positions. -/
theorem zeroBill (F : Plan) :
    size F 0 + Joint.paid F.root 0 + late F 7 ≤ 10 + toll F 0 := by
  rw [toll,Joint.margin,Joint.fee,delta,feeAt,if_neg (by decide),
    if_pos (by decide),if_neg (by decide),show billAt 0 = 14 by decide,
    show prev 0 = 7 by decide,(budgets _).2.2.1]
  unfold late W;omega

theorem oneBill (F : Plan) :
    size F 1 + Joint.paid F.root 1 ≤ 10 + toll F 1 + late F 1 := by
  rw [toll,Joint.margin,Joint.fee,delta,feeAt,if_pos (by decide),
    if_neg (by decide),if_pos (by decide),show billAt 1 = 14 by decide,
    (budgets _).2.2.1]
  unfold late W;omega

theorem threeBill (F : Plan) :
    size F 3 + Joint.paid F.root 3 + late F 2 ≤ 13 + toll F 3 := by
  rw [toll,Joint.margin,Joint.fee,delta,feeAt,if_neg (by decide),
    if_pos (by decide),if_neg (by decide),show billAt 3 = 17 by decide,
    show prev 3 = 2 by decide,(budgets _).2.2.1]
  unfold late W;omega

theorem fourBill (F : Plan) :
    size F 4 + Joint.paid F.root 4 ≤ 10 + toll F 4 + late F 4 := by
  rw [toll,Joint.margin,Joint.fee,delta,feeAt,if_pos (by decide),
    if_neg (by decide),if_pos (by decide),show billAt 4 = 14 by decide,
    (budgets _).2.2.1]
  unfold late W;omega

theorem linkTwo (p : Valid F) :
    2 + late F 1 + spare F 1 ≤ toll F 2 + Joint.paid F.root 1 + late F 2 := by
  have h := (ordinaryCost p (i:=2) (by decide) (by decide)).1
  rw [show prev 2 = 1 by decide,restPrice,if_neg (by decide)] at h
  have := (charge p (i:=1) (by decide)).1
  unfold spare;omega

theorem linkFive (p : Valid F) :
    2 + late F 4 + spare F 4 ≤ toll F 5 + Joint.paid F.root 4 + late F 5 ∧
    2 + late F 4 + spare F 4 ≤ toll F 5 + Joint.paid F.root 4 + toll F 6 + late F 6 ∧
    2 + late F 4 + spare F 4 ≤ toll F 5 + Joint.paid F.root 4 + toll F 6 + toll F 7 + late F 7 := by
  have h := (ordinaryCost p (i:=5) (by decide) (by decide)).1
  have u := (ordinaryCost p (i:=6) (by decide) (by decide)).1
  have v := (ordinaryCost p (i:=7) (by decide) (by decide)).1
  rw [show prev 5 = 4 by decide,restPrice,if_neg (by decide)] at h
  rw [show prev 6 = 5 by decide,restPrice,if_neg (by decide)] at u
  rw [show prev 7 = 6 by decide,restPrice,if_neg (by decide)] at v
  have x := (tables (W F 5)).2.1
  have y := (tables (W F 6)).2.1
  have := (charge p (i:=4) (by decide)).1
  unfold spare;exact ⟨by omega,by omega,by omega⟩

theorem returnSeven (p : Valid F) (boost : HeadBound F) :
    3 + late F 7 ≤ toll F 0 + delta F 1 + Joint.paid F.root 7 := by
  have h := (firstStep p).1
  by_cases e : 2 ≤ Joint.paid F.root 7
  · omega
  by_cases z : Joint.paid F.root 7 = 0
  · have a := highEmptyStep p boost z;have b := (emptyHigh p z).1;omega
  by_cases v : delta F 1 = 0
  · have w := leftBill p (by omega) (.inl v);unfold late at *;omega
  have a := (firstStep p).2;omega

theorem clean34567 (p : Valid F) :
    57 + Joint.paid F.root 0 + Joint.paid F.root 1 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have h0 := middleTail p (totalTail F) (cheapTail p)
  unfold totalTail at h0
  omega

theorem clean3467 (p : Valid F) :
    48 + Joint.paid F.root 0 + Joint.paid F.root 1 + spare F 5 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have x5 := five p
  have h0 := (thirdStep p).1
  have h1 := (cycleTail p).2.2
  omega

theorem clean3457 (p : Valid F) :
    48 + Joint.paid F.root 0 + Joint.paid F.root 1 + spare F 6 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have x6 := six p
  have h0 := (thirdStep p).1
  have h1 := (cycleTail p).1
  omega

theorem clean3456 (p : Valid F) :
    47 + Joint.paid F.root 0 + Joint.paid F.root 1 ≤
      Joint.kept F.root + size F 3 + size F 4 + size F 5 + size F 6 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x2 := two p
  have x7 := seven p
  have h0 := (thirdStep p).2
  have h1 := (thirdStep p).1
  have h2 := stepCharge p (i:=7) (by decide)
  have h3 := charge p (i:=7) (by decide)
  by_cases z : late F 7 = 0
  · by_cases n : feeds (W F 7)
    · have := h3.2.1 n;omega
    have := h0 n z;omega
  have := h2.1 z
  omega

theorem clean01567 (p : Valid F) :
    53 + Joint.paid F.root 2 + Joint.paid F.root 3 + spare F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have h0 := (firstStep p).1
  have h1 := (linkFive p).2.2
  omega

theorem clean0167 (p : Valid F) :
    43 + Joint.paid F.root 2 + Joint.paid F.root 3 + Joint.paid F.root 4 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x5 := five p
  have h0 := (firstStep p).1
  have h1 := (cycleTail p).2.2
  omega

theorem clean0157 (p : Valid F) :
    45 + Joint.paid F.root 2 + Joint.paid F.root 3 + spare F 4 + spare F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x6 := six p
  have h0 := (firstStep p).1
  have h1 := (linkFive p).1
  have h2 := (cycleTail p).1
  omega

theorem clean0156 (p : Valid F) (boost : HeadBound F) :
    45 + Joint.paid F.root 2 + Joint.paid F.root 3 + spare F 4 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 5 + size F 6 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x2 := two p
  have x3 := threeBill F
  have x4 := fourBill F
  have x7 := seven p
  have h0 := returnSeven p boost
  have h1 := (linkFive p).2.1
  omega

theorem clean01267 (p : Valid F) :
    54 + Joint.paid F.root 3 + Joint.paid F.root 4 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x3 := threeBill F
  have x4 := fourBill F
  have x5 := five p
  have h0 := headStep p
  unfold leftSide at h0
  have h1 := (cycleTail p).2.2
  omega

theorem clean0127 (p : Valid F) :
    44 + Joint.paid F.root 3 + Joint.paid F.root 4 + Joint.paid F.root 5 + spare F 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x3 := threeBill F
  have x4 := fourBill F
  have x5 := five p
  have x6 := six p
  have h0 := headStep p
  unfold leftSide at h0
  have h1 := (cycleTail p).1
  omega

theorem clean0126 (p : Valid F) (boost : HeadBound F) :
    45 + Joint.paid F.root 3 + Joint.paid F.root 4 + spare F 5 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 + size F 6 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x3 := threeBill F
  have x4 := fourBill F
  have x5 := five p
  have x7 := seven p
  have h0 := returnSeven p boost
  have h1 := (cycleTail p).2.1
  omega

theorem clean23467 (p : Valid F) :
    59 + Joint.paid F.root 0 + spare F 1 + spare F 5 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x5 := five p
  have h0 := linkTwo p
  have h1 := (midStep p).1
  have h2 := (cycleTail p).2.2
  omega

theorem clean23457 (p : Valid F) :
    59 + Joint.paid F.root 0 + spare F 1 + spare F 6 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 5 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x6 := six p
  have h0 := linkTwo p
  have h1 := (midStep p).1
  have h2 := (cycleTail p).1
  omega

theorem clean23456 (p : Valid F) :
    58 + Joint.paid F.root 0 + spare F 1 ≤
      Joint.kept F.root + size F 2 + size F 3 + size F 4 + size F 5 + size F 6 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x7 := seven p
  have h0 := linkTwo p
  have h1 := sixBill p
  unfold throughSix at h1
  have h2 := stepCharge p (i:=7) (by decide)
  by_cases z : late F 7 = 0
  · omega
  have := h2.1 z
  omega

theorem clean2567 (p : Valid F) :
    44 + Joint.paid F.root 0 + Joint.paid F.root 3 + spare F 1 + spare F 4 ≤
      Joint.kept F.root + size F 2 + size F 5 + size F 6 + size F 7 := by
  have s := summary p
  have e1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x0 := zeroBill F
  have x1 := oneBill F
  have x3 := threeBill F
  have x4 := fourBill F
  have h0 := linkTwo p
  have h1 := (linkFive p).2.2
  omega

end
end MC.Cut.Strip.Bundle.Stage
