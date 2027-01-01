import ExactSlots
import BoundaryUse
namespace MC.Reverse
open MC.Sharing MC.Short

theorem scoreBound {gs : List Gate} {t : Bool} (ok : Run t gs) (fr : Fresh gs) :
    (if t then 6 else 5 : Int) ≤ score t gs := by
  have h := strongCost ok fr
  rw [account] at h
  unfold score extra N HH
  cases t <;> simp at h ⊢ <;> omega

theorem noGainFromSlots {a b : Nat}
    (p : ∀ S, ShortSystem false S → a ≤ S.length)
    (q : ∀ S, ShortSystem true S → b ≤ S.length) :
    a + b ≤ 12 ∧ 1664 + 8*(a + b) < 24*74 := by
  obtain ⟨F,f,e⟩ := ExactSlots.forwardInterval.2
  obtain ⟨T,t,l⟩ := ExactSlots.transposeExact.2
  have := p F f
  have := q T t
  omega

/-- If the remaining endpoint 74 is attained, one pair of minima obeys
all the following inequalities simultaneously, for all selectors. -/
theorem at74 {gs : List Gate} (hc : Computes gs) (n : gs.length = 74) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ F.length = 74 ∧ T.length = 74 ∧
      5 ≤ score false F ∧ 6 ≤ score true T ∧ 11 ≤ tally F T ∧ tally F T ≤ 14 ∧
      ∀ f g, 4*tally F T + 3*(pressure false f F + pressure true g T) ≤ 56 := by
  obtain ⟨F,T,h,k,m,l,e,p⟩ := weighted hc 3 6
  have fl := bound74 h
  have a : 5 ≤ score false F := scoreBound h (freshLeast h m)
  have mt : Least T.length := l.symm ▸ m
  have b : 6 ≤ score true T := scoreBound k (freshLeast k mt)
  have u (f g : Test) : 4*tally F T + 3*(pressure false f F + pressure true g T) ≤ 56 := by
    have := p f g
    omega
  have emptyP (t : Bool) (L : List Gate) : pressure t empty L = 0 := by
    have z (x : Mask) : flag t empty x = 0 := by simp [flag,counted,empty]
    have s (A : Board) : fBank t empty A = 0 := by
      induction A with
      | nil => rfl
      | cons w A ih => cases w; rw [fBank_cons,z,ih];rfl
    have r : press t empty L = 0 := by
      induction L with
      | nil => rfl
      | cons g L ih => rw [press_cons,excess,z,z,z,ih];rfl
    rw [pressure,r,s,s];rfl
  have v := u empty empty
  rw [emptyP,emptyP] at v
  exact ⟨F,T,h,k,m,by omega,by omega,a,b,by unfold tally;omega,by omega,u⟩

#print axioms MC.Reverse.noGainFromSlots
#print axioms MC.Reverse.at74
end MC.Reverse
