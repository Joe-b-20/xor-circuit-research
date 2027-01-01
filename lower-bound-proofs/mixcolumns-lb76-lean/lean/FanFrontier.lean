import FanCharge
import Lower76
namespace MC.Reverse.Four
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

variable {gs F T : List Gate} {e a : Int}

/-- The same selected shortest pair obeys both fanout bounds, the
missing-label bound, and the incident-contact budget. -/
structure Combined (F T : List Gate) (e a : Int) : Prop where
  stable : Stable F T e a
  fanF : fan F (start false) ≤ Y T
  fanT : fan T (start true) ≤ Y F
  few : 7 ≤ Y F + HH false F + stat false F dark + 2 * ((thin F).length : Int)
  charge : 2*(((absent false F).map fun x => (users F x).length).sum : Int) + 7 ≤
      8*((absent false F).length : Int) + 4*Y T + Y F + HH false F + stat false F dark
  cost : 71 ≤ 6*((absent false F).length : Int) + 4*Y T + 3*(Y F + HH false F) +
      3*stat false F dark + 2*repeatRank false F
  at76 : F.length = 76 → Island.At76 F T

theorem selected (hc : Computes gs) :
    ∃ F T e a, Combined F T e a ∧ F.length ≤ gs.length := by
  obtain ⟨F,T,e,a,h,n,b,c⟩ := simultaneousFan hc
  have fr := freshLeast h.forward h.minimum
  have u := aggregateFan h.forward fr (start false)
  have k := budget h.forward fr (start false)
  exact ⟨F,T,e,a,⟨h,b,c,thinBudget h.forward fr,by omega,by omega,Island.ordinaryCount h⟩,n⟩

theorem Combined.numerical (p : Combined F T e a) :
    31 ≤ 6*((absent false F).length : Int) + 4*Y T + 3*(Y F + HH false F) +
      3*stat false F dark := by
  have r : repeatRank false F ≤ 20 :=
    repeatBound p.stable.forward (freshLeast p.stable.forward p.stable.minimum)
  have := p.cost
  omega

theorem Combined.six (p : Combined F T e a) (low : Y F + HH false F + stat false F dark ≤ 0)
    (te : Y T = 0) : 6 ≤ (absent false F).length := by
  have := p.numerical
  omega

theorem Combined.computes (p : Combined F T e a) : Computes F :=
  ⟨p.stable.forward.1,fun _ m => p.stable.forward.2 (List.mem_append.mpr (.inr m))⟩

theorem frontier76 (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Combined F T e a ∧ F.length = 76 ∧ T.length = 76 := by
  obtain ⟨F,T,e,a,p,l⟩ := selected hc
  have := unrestricted76 p.computes
  have x := p.stable.sameLength
  exact ⟨F,T,e,a,p,by omega,by omega⟩

theorem criterion77 :
    (∀ g, Computes g → 77 ≤ g.length) ↔ ¬ ∃ F T e a, Combined F T e a ∧ F.length = 76 := by
  constructor
  · rintro h ⟨F,T,e,a,p,n⟩
    have := h F p.computes
    omega
  intro no g h
  apply Nat.le_of_not_gt
  intro gt
  obtain ⟨F,T,e,a,p,l,_⟩ := frontier76 h (by omega)
  exact no ⟨F,T,e,a,p,l⟩

theorem criterion88 :
    Optimal88 ↔ ¬ ∃ F T e a, Combined F T e a ∧ F.length ≤ 87 := by
  constructor
  · rintro h ⟨F,T,e,a,p,n⟩
    have := h.2 F p.computes
    omega
  intro no
  refine ⟨upper88,?_⟩
  intro g h
  obtain ⟨F,T,e,a,p,l⟩ := selected h
  have : ¬ F.length ≤ 87 := fun k => no ⟨F,T,e,a,p,k⟩
  omega

#print axioms MC.Reverse.Four.frontier76
#print axioms MC.Reverse.Four.criterion77
#print axioms MC.Reverse.Four.criterion88
end MC.Reverse.Four
