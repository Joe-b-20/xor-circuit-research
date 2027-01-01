import NineEnd
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3500000
variable {F T gs : List Gate} {e a : Int}

/-- All circuit constraints in this result follow from the unrestricted
    computation and the choice of the minimum pair. -/
theorem pressureThree (p : Stable F T e a) (n : F.length = 76) :
    overflowAt false F + overflowAt true T ≤ 3 := by
  obtain ⟨i,j⟩ := Matching.exactPay p
  have := ceiling p n
  have := (Ten.both p n).2
  omega

def load (t : Bool) (gs : List Gate) := visits (gs.flatMap eqn) (core t)

theorem triangle (p : Stable F T e a) (n : F.length = 76) :
    94 ≤ load false F ∧ load false F ≤ 97 ∧
    95 ≤ load true T ∧ load true T ≤ 98 ∧
    load false F + load true T =
      192 + (overflowAt false F + overflowAt true T : Nat) ∧
    (overflowAt false F + overflowAt true T = 3 →
      load false F = 97 ∧ load true T = 98 ∧
      overflowAt false F + 2*score false F ≤ (20:Int) ∧
      overflowAt true T + 2*score true T ≤ (18:Int)) := by
  have i := Matching.volume p.forward (freshLeast p.forward p.minimum)
  have j := Matching.volume p.dual (freshLeast p.dual (p.sameLength.symm ▸ p.minimum))
  have w := p.sameLength
  have r := Ten.reverseLimits p n
  obtain ⟨u,v⟩ := Matching.exactPay p
  have := ceiling p n
  have := (Ten.both p n).2
  unfold load
  omega

/-- Any unrestricted circuit at or below 76 yields a selected pair whose
    boundary counts lie among just ten possible ordered pairs of numbers. -/
theorem frontier (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Stable F T e a ∧ F.length = 76 ∧ T.length = 76 ∧
      overflowAt false F + overflowAt true T ≤ 3 ∧
      94 ≤ load false F ∧ load false F ≤ 97 ∧
      95 ≤ load true T ∧ load true T ≤ 98 ∧
      load false F + load true T = 192 + (overflowAt false F + overflowAt true T : Nat) ∧
      (Matching.singles false F).length + (Matching.singles true T).length = 64 ∧
      Matching.Separated false F ∧ Matching.Separated true T ∧
      3 ≤ Y T + HH true T + stat true T Dense.budget := by
  obtain ⟨F,T,e,a,p,lo,hi,b,i,j,k,_⟩ := Dense.below88 hc (by omega)
  have h : F.length = 76 := by omega
  obtain ⟨v,w,x,y,z,_⟩ := triangle p h
  exact ⟨F,T,e,a,p,h,p.sameLength.trans h,pressureThree p h,v,w,x,y,z,b,i,j,k⟩
#print axioms MC.Rim.pressureThree
#print axioms MC.Rim.frontier
end MC.Rim
