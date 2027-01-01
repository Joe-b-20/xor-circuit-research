import RelayAlone
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i r : Nat}

def headPrice (F : Plan) (i : Nat) := Joint.margin F.root i + L Kind.first (W F i)
theorem nearPaid (p : near F i) : 0 < L Kind.first (W F i) :=
  (show ∀ x ∈ Back.nearSet, 0 < L Kind.first x by native_decide) _ p

theorem endsPositive (p : Valid F) :
    1 ≤ toll F 0 + delta F 1 ∧ 1 ≤ toll F 3 + delta F 4 ∧ 1 ≤ leftSide F := by
  have a : 1 ≤ toll F 0 + delta F 1 := by
    by_cases k : delta F 1 = 0
    · have := leftBill p (by omega) (.inl k);omega
    omega
  have b : 1 ≤ toll F 3 + delta F 4 := by
    by_cases k : delta F 4 = 0
    · have := (mid p (automatic p (.inl k))).1;omega
    omega
  exact ⟨a,b,by unfold leftSide;have h : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl;omega⟩

theorem exceptSolo (p : Valid F) (s : r ∈ Ripple.singles) :
    3 + toll F r ≤ leftSide F + rightSide F := by
  obtain ⟨a,b,y⟩ := endsPositive p
  have h1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have h4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  by_cases e : r = 2
  · subst r;unfold leftSide rightSide
    apply Nat.le_of_not_gt;intro u
    have nd : delta F 1 ≠ 0 := by intro t;have := leftBill p (by omega) (.inl t);omega
    have k := tailFour p (by unfold totalTail;omega) (atZero p (by omega) (by omega))
    have := (mid p (automatic p (by by_cases v : delta F 4 = 0;exact .inl v;exact .inr ⟨by omega,k⟩))).1
    omega
  have z : 3 ≤ leftSide F + toll F 3 + delta F 4 := by
    by_cases d : delta F 4 = 0
    · have := (mid p (automatic p (.inl d))).1;omega
    by_cases g : leftSide F = 1
    · have := (smallLeft p g).2.2.2.2;omega
    omega
  have v : r = 5 ∨ r = 6 ∨ r = 7 := by simp [Ripple.singles] at s;omega
  unfold rightSide;rcases v with rfl|rfl|rfl <;> omega

theorem exceptLeft (p : Valid F) :
    3 ≤ toll F 2 + rightSide F + L Kind.step (W F 7) + headPrice F 1 := by
  have h4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have b := (endsPositive p).2.1
  have two : 2 ≤ rightSide F + L Kind.step (W F 7) := by
    unfold rightSide
    apply Nat.le_of_not_gt;intro u
    have k := cheapTail p (by unfold totalTail;omega) (by omega)
    have := (mid p (automatic p (by by_cases v : delta F 4 = 0;exact .inl v;exact .inr ⟨by omega,k⟩))).1
    omega
  apply Nat.le_of_not_gt;intro u
  unfold headPrice at u
  have g : 0 < toll F 3 := by
    apply Nat.lt_of_not_ge;intro d
    have := nearPaid (down1 p (by omega) (by omega) (atThree p (by omega) (by omega)))
    omega
  unfold rightSide at two u
  by_cases d : delta F 4 = 0
  · have := mid p (automatic p (.inl d))
    have := this.2.1 (by have := this.1;omega);omega
  have k := cheapTail p (by unfold totalTail;omega) (by omega)
  have := (mid p (automatic p (.inr ⟨by omega,k⟩))).2.1 (by omega)
  omega

theorem exceptMiddle (p : Valid F) :
    3 ≤ leftSide F + L Kind.step (W F 2) + L Kind.first (W F 4) + totalTail F := by
  have h1 : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have y := (endsPositive p).2.2
  have two : 2 ≤ leftSide F + L Kind.step (W F 2) := by
    apply Nat.le_of_not_gt;intro u
    obtain ⟨_,v,a,_⟩ := smallLeft p (by omega)
    unfold leftSide at u
    have m := freeStep p (i:=2) (by decide) (by decide) (by decide) (by decide) (by decide)
      v (by rw [show prev 2 = 1 by decide];omega) (by omega)
    have := leftBill p (by omega) (.inr m);omega
  apply Nat.le_of_not_gt;intro u
  have h : L Kind.step (W F 7) ≠ 0 := by
    intro e;have := nearPaid (cheapTail p (by omega) e);omega
  have z : 0 < toll F 0 := by
    apply Nat.lt_of_not_ge;intro v
    exact h (cheapHigh p (by omega) (by unfold totalTail toll at u;omega))
  unfold leftSide at y two u
  by_cases v : delta F 1 = 0
  · have := leftBill p (by omega) (.inl v);omega
  have m := freeStep p (i:=2) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by omega) (by rw [show prev 2 = 1 by decide];omega) (by omega)
  have := leftBill p (by omega) (.inr m);omega
end
end MC.Cut.Strip.Bundle
