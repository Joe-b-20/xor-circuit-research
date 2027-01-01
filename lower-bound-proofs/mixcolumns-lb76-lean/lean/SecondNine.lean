import SecondExit
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim TwoGap Triple LastPressure

theorem nineShape (p : Valid F) (l : F.length ≤ 76) (h : Saturated F)
    (s : affected F ⊆ [0,2,3]) (n : 9 ≤ (F.filter Triple.helper).length) :
    Joint.paid F 1 = 1 ∧ Joint.paid F 2 = 1 ∧ (spare F).length = 0 ∧ fees F = 12 ∧
    (F.filter Triple.helper).length = 9 ∧ (F.filter Triple.terminal).length = 16 := by
  have j := budget p l h s
  obtain ⟨P,a,v,t,e⟩ := h.1
  obtain ⟨lo,hi,_⟩ := Bundle.Stage.paidFacts v (by omega)
  rw [a] at lo hi
  unfold LastPressure.pressure at j
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := Triple.eleven p
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have z : fees F ≤ 11 → False := by
    unfold fees
    intro w
    by_cases k : spareCount F [5,6,7] 2 = 0
    · have a := paidFour p w c k
      omega
    exact noSingleSpare p c (show spareCount F [5,6,7] 2 ≤ 1 by omega) w (by omega)
  have zn := Nat.lt_of_not_le z
  unfold fees at zn ⊢
  unfold spareCount at j
  unfold spare
  omega

theorem nineBranch (p : Core.Least F) (l : F.length ≤ 76) (q : routedCost F = 95)
    (n : 9 ≤ (F.filter Triple.helper).length) :
    branchBlocks F = [2] ∧
    ∃ X Y, Locked F 0 3 X ∧ Locked F 3 0 Y ∧
      ∀ g, dualPick F g → val g = X ^^^ Y ^^^ (val g &&& stripe 7) := by
  have s := Physical.only023 p l q
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) sub (by decide)
  have a := at95 p.valid l q
  obtain ⟨u,_,w,_⟩ := nineShape p.valid l a.2.2.2.2.1 sub n
  have k := mustBranch p.valid c w (by simp [s]) (by omega)
  have h : branchBlocks F = [2] := by
    obtain ⟨v,o⟩ := List.length_eq_one_iff.mp a.2.1
    rw [o] at k
    rw [o,←List.mem_singleton.mp k]
  exact ⟨h,lockedPair95 p l q (by simp [h]) (by simp [h])⟩
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
