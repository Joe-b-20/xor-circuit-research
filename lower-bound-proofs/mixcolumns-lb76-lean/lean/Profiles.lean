import Minimum

namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500

/-- A simultaneous necessary condition. The two circuits have minimum
size and their two charges must fit in a single budget. -/
theorem paired {t : Bool} {gs : List Gate} (ok : Run t gs) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ invoice false F + invoice true T ≤ 24 * (F.length : Int) := by
  obtain ⟨b,L,h,l,e⟩ := minimal ok
  obtain ⟨_,u,_,other,key,key',a,_⟩ := transpose h (freshLeast h l)
  have init : ∃ F v, Run false F ∧ Bill F (billKey false) v ∧ F.length = L.length := by
    cases b
    · exact ⟨L,u,h,key,rfl⟩
    exact ⟨_,_,other,key',Nat.le_antisymm a (l _ _ other)⟩
  apply Classical.byContradiction
  intro fail
  have grow (n : Nat) : ∃ F v, Run false F ∧ Bill F (billKey false) v ∧
      F.length = L.length ∧ (n : Int) ≤ v := by
    induction n with
    | zero =>
      obtain ⟨F,v,A,B,E⟩ := init
      exact ⟨F,v,A,B,E,B.range.1⟩
    | succ n ih =>
      obtain ⟨F,v,A,B,E,N⟩ := ih
      have k : Least F.length := E.symm ▸ l
      obtain ⟨T,w,C,D,Q,J⟩ := iterate A k B
      have k' : Least T.length := Q.symm ▸ k
      obtain ⟨R,r,H,U,X,Y⟩ := iterate C k' D
      have no : ¬ invoice false F + invoice true T ≤ 24 * (F.length : Int) :=
        fun z => fail ⟨F,T,A,C,k,Q,Nat.le_trans (Nat.le_of_eq E) e,z⟩
      have yy : invoice true T + w ≤ 12 * (T.length : Int) + r := Y.1
      have jj := J.1
      exact ⟨R,r,H,U,X.trans (Q.trans E),by omega⟩
  obtain ⟨_,_,_,bill,Z,K⟩ := grow (12 * L.length + 1)
  have := bill.range
  omega

def extra (t : Bool) (gs : List Gate) : Int :=
  ((gs.filter (token t)).length : Int) - (gs.filter (bb t)).length
def HH (t : Bool) (gs : List Gate) : Int := hh (core t) oddMask gs
def N (t : Bool) (gs : List Gate) : Int := (gs.filter (outside t)).length
def score (t : Bool) (gs : List Gate) := extra t gs + N t gs + HH t gs
def tally (F T : List Gate) : Int := score false F + score true T

theorem profile {gs : List Gate} (hc : Computes gs) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ 832 + 4 * tally F T ≤ 12 * (F.length : Int) := by
  obtain ⟨F,T,a,b,c,d,e,p⟩ := paired (asRun hc)
  refine ⟨F,T,a,b,c,d,e,?_⟩
  have := hits a
  have := hits b
  rw [account,account] at p
  unfold tally score extra HH N
  omega

theorem screen87 {gs : List Gate} (hc : Computes gs) (size : gs.length ≤ 87) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ tally F T ≤ 53 := by
  obtain ⟨F,T,a,b,c,d,e,p⟩ := profile hc
  exact ⟨F,T,a,b,c,d,e,by omega⟩

#print axioms MC.Reverse.paired
#print axioms MC.Reverse.profile
#print axioms MC.Reverse.screen87
end MC.Reverse
