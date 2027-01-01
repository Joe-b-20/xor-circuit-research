import BundlePaid
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}

theorem tiny (p : Valid F) (c : totalCost F ≤ 87) :
    leftSide F + toll F 3 + delta F 4 + totalTail F ≤ 4 ∧ 1 ≤ leftSide F ∧
    2 ≤ leftSide F + toll F 3 ∧ ¬Funded F ∧
    (delta F 4 = 1 ∧ ¬near F 4 ∨ delta F 4 = 2 ∧ near F 4) := by
  have n : ¬Funded F := by intro t;have := funded88 p t;omega
  have b : leftSide F + toll F 3 + delta F 4 + totalTail F ≤ 4 := by
    have a := splitBound p
    change 83 + leftSide F + rightSide F ≤ totalCost F at a
    have h : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
    unfold rightSide at a;unfold totalTail;omega
  have y : 1 ≤ leftSide F := by
    have h : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
    unfold leftSide
    by_cases k : delta F 1 = 0
    · have := leftBill p (by omega) (.inl k);omega
    omega
  have q : 2 ≤ leftSide F + toll F 3 := by
    by_cases h : leftSide F = 1
    · have := (smallLeft p h).2.2.2.2;omega
    omega
  refine ⟨b,y,q,n,?_⟩
  have v : ¬(delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4) := fun e => n (automatic p e)
  by_cases e : delta F 4 = 1
  · exact .inl ⟨e,fun l => v (.inr ⟨e,l⟩)⟩
  have a : delta F 4 ≠ 0 := fun l => v (.inl l)
  have z : toll F 7 = 0 := by unfold totalTail at b;omega
  refine .inr ⟨by omega,tailFour p (by omega) ?_⟩
  by_cases g : leftSide F = 1
  · exact atZero p (smallLeft p g).1 z
  exact cheapSeven p (by omega) (by omega) z

/-- The last possible short budget forces an exact length, even without
any common ancestry between the eight programs. -/
theorem pin (p : Valid F) (c : totalCost F ≤ 87) : (circuit3 F).length = 13 := by
  obtain ⟨b,y,q,_,v⟩ := tiny p c
  have n := len3 p
  have m := (basicBill p).1
  have e : toll F 1 = Joint.margin F.root 1 + delta F 1 := rfl
  have d : toll F 7 ≤ totalTail F := by unfold totalTail;omega
  have blocked (z : toll F 0 = 0) (t : totalTail F = 0) (l : delta F 4 = 1) : False :=
    (v.resolve_right (by intro h;omega)).2 (tailFour p t (atZero p z (by omega)))
  by_cases j : toll F 3 = 0
  · omega
  have j1 : toll F 3 = 1 := by
    by_cases a : toll F 3 = 1
    · exact a
    exact (blocked (smallLeft p (by omega)).1 (by omega) (by omega)).elim
  by_cases z : L Kind.step (W F 2) = 0
  · have g : leftSide F = 1 ∨
        (leftSide F = 2 ∧ totalTail F = 0 ∧ 0 < toll F 0 ∧ ¬near F 4) := by
      by_cases h : leftSide F = 1
      · exact .inl h
      exact .inr ⟨by omega,by omega,Nat.lt_of_not_ge (fun u =>
        blocked (by omega) (by omega) (by omega)),(v.resolve_right (by intro h;omega)).2⟩
    unfold leftSide at g
    have r : delta F 1 = 0 ∨ near F 1 := by
      by_cases h : delta F 1 = 0
      · exact .inl h
      exact .inr (freeStep p (i:=2) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by omega) (by rw [show prev 2 = 1 by decide];omega) z)
    have k := leftBill p (by omega) r
    rcases g with l|l
    · omega
    exact (l.2.2.2 (cheapTail p l.2.1 (by omega))).elim
  omega

/-- The base need not compute a single output. The eight programs may
choose their own masks, recipes, cancellations and depths. -/
theorem cost88 (p : Valid F) : 88 ≤ totalCost F := by
  apply Nat.le_of_not_gt;intro c
  obtain ⟨_,_,_,n,k⟩ := tiny p (by omega)
  have s := getOffer p (by rcases k with v|v;exact .inl (by omega);exact .inr v)
  obtain ⟨w,o⟩ := run3 p
  exact n (Supply.forcePay w o (basic3 p) (pin p (by omega)) List.mem_cons_self s)

#print axioms cost88

end
end MC.Cut.Strip.Bundle
