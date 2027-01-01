import Pressure

namespace MC.Reverse
open MC.Sharing MC.Short
set_option maxHeartbeats 4000000

def allB : Test := fun _ => true

/-- Debit of two units per boundary, with the terminal use included. -/
theorem boundaryTerm (t : Bool) (g : Gate) :
    8 * excess t allB g = 8 + 8 * oo g - due t g + 2 * counted (hit t g) := by
  have h : (kind t (val g)).odd = ((kind t g.1).odd ^^ (kind t g.2).odd) := by
    rw [kindOdd,kindOdd,kindOdd];exact odd_additive _ _
  simp only [excess,flag,allB,due,hit,token,bb,oo,← kindOdd t,← testK_eq]
  generalize kind t (val g) = c at *
  generalize kind t g.1 = a at *
  generalize kind t g.2 = b at *
  revert h
  cases a <;> cases b <;> cases c <;> decide

theorem pressTotal (t : Bool) (gs : List Gate) :
    8 * press t allB gs = 8 * (gs.length : Int) + 8 * X gs - invoice t gs +
      2 * ((gs.filter (hit t)).length : Int) := by
  induction gs with
  | nil => simp [invoice,press,X]
  | cons g gs ih =>
    have step : ((List.filter (hit t) (g::gs)).length : Int) =
        counted (hit t g) + (gs.filter (hit t)).length := by
      rw [List.filter_cons];unfold counted;split <;> simp <;> omega
    rw [show invoice t (g::gs) = due t g + invoice t gs by simp [invoice],
        show X (g::gs) = oo g + X gs by simp [X],press_cons,step,List.length_cons]
    have := boundaryTerm t g
    omega

theorem exact_hits {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    (gs.filter (hit t)).length = 32 := by
  have nd : (gs.map val).Nodup := by
    clear ok
    induction gs with
    | nil => simp
    | cons g gs ih =>
      exact List.nodup_cons.mpr ⟨fun x => fr.1 (tailVal x),ih fr.2⟩
  have nodup := nd.sublist ((List.filter_sublist (p:=hit t) (l:=gs)).map val)
  have sub : (gs.filter (hit t)).map val ⊆ rows t := by
    intro x m
    obtain ⟨g,a,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,b⟩ := List.mem_filter.mp a
    have e : val g ∈ inputs ++ rows t := (kindB t _).mp (beq_iff_eq.mp b)
    exact (List.mem_append.mp e).resolve_left
      (fresh_outside fr _ (List.mem_map_of_mem h))
  have le := Sharing.length_le nodup sub
  have ⟨p,_,_,_,l,_⟩ := endpoints t
  rw [List.length_map,← p,primary,List.length_map,l] at le
  exact Nat.le_antisymm le (hits ok)

theorem paidB (t : Bool) :
    fBank t allB (start t) = 32 ∧ fBank t allB (stop t) = 32 := by
  cases t <;> native_decide

theorem totalUses {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    pressure t allB gs = (gs.length : Int) + X gs - score t gs - 128 := by
  have e := pressTotal t gs
  rw [account,exact_hits ok fr] at e
  unfold pressure score extra N HH
  obtain ⟨i,j⟩ := paidB t
  omega

/-- Subtract the net excess from the positive excess. For a shortest circuit
this counts boundary signals with just one use. -/
def deficit (t : Bool) (gs : List Gate) := P t gs - pressure t allB gs

theorem costIdentity {F T : List Gate} (f : Run false F) (t : Run true T)
    (u : Fresh F) (v : Fresh T) :
    cost F T = (F.length : Int) + T.length + deficit false F + deficit true T - 64 := by
  unfold cost tally deficit
  rw [totalUses f u,totalUses t v]
  omega

theorem somePair {gs : List Gate} (hc : Computes gs) :
    ∃ F T, Run false F ∧ Run true T ∧ Least F.length ∧ T.length = F.length ∧
      F.length ≤ gs.length ∧ deficit false F + deficit true T ≤ 64 := by
  obtain ⟨F,T,f,t,m,l,e,p⟩ := pressureBound hc
  have mt : Least T.length := l.symm ▸ m
  rw [costIdentity f t (freshLeast f m) (freshLeast t mt)] at p
  exact ⟨F,T,f,t,m,l,e,by omega⟩

#print axioms MC.Reverse.costIdentity
#print axioms MC.Reverse.somePair
end MC.Reverse
