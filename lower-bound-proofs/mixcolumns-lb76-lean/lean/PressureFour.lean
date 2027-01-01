import TenLimit
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse MC.Next
set_option maxHeartbeats 2300000
variable {F T gs : List Gate} {e a : Int}

theorem reverseLimits (h : Stable F T e a) (n : F.length = 76) :
    2*(overflowAt false F : Int) + 2*score false F + 2*X F + score true T ≤ 60+X T ∧
    2*(overflowAt true T : Int) + 2*score true T + 2*X T + score false F ≤ 60+X F ∧
    score false F + score true T + 3*(X F + X T) ≤ 200 := by
  obtain ⟨u,v⟩ := Matching.exactPay h
  have i := h.fTagged
  have j := h.tTagged
  have p := h.fOdd
  have k := h.tOdd
  omega

theorem both (h : Stable F T e a) (n : F.length = 76) :
    X F ≤ score false F + 22 ∧ X T ≤ score true T + 22 := by
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have f : 5 ≤ score false F := scoreBound h.forward ff
  have t : 6 ≤ score true T := scoreBound h.dual ft
  obtain ⟨i,j,w⟩ := reverseLimits h n
  constructor
  · apply Int.le_of_not_gt
    intro high
    have small : score false F ≤ 9 := by omega
    have r : score false F = 9 ∧ X F = 32 ∧ Y F = 0 ∧ (absent false F).length = 9 :=
      large h.forward ff n small (by omega)
    exact exceptional h.forward ff n r (by omega)
  apply Int.le_of_not_gt
  intro high
  have := ceiling h.dual ft (h.sameLength.trans n) (by omega)
  omega

theorem pressureFour (h : Stable F T e a) (n : F.length = 76) :
    overflowAt false F + overflowAt true T ≤ 4 := by
  obtain ⟨u,v⟩ := Matching.exactPay h
  have := both h n
  omega

theorem visits76 (h : Stable F T e a) (n : F.length = 76) :
    visits (F.flatMap eqn) (core false) ≤ 98 ∧
    visits (T.flatMap eqn) (core true) ≤ 98 ∧
    94 ≤ visits (F.flatMap eqn) (core false) ∧
    94 ≤ visits (T.flatMap eqn) (core true) := by
  have i := Matching.volume h.forward (freshLeast h.forward h.minimum)
  have j := Matching.volume h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))
  have w := h.sameLength
  obtain ⟨u,v⟩ := Matching.exactPay h
  have := both h n
  omega

theorem top (h : Stable F T e a) (n : F.length = 76)
    (p : overflowAt false F + overflowAt true T = 4) :
    X F = score false F + 22 ∧ X T = score true T + 22 ∧
    overflowAt false F + 2*score false F ≤ (19 : Int) ∧
    overflowAt true T + 2*score true T ≤ (19 : Int) := by
  obtain ⟨u,v⟩ := Matching.exactPay h
  have i := both h n
  have j := reverseLimits h n
  omega
#print axioms MC.Ten.pressureFour
#print axioms MC.Ten.visits76
end MC.Ten
