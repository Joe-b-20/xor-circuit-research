import Rates
namespace MC.Reverse.G75
open MC.Short MC.Sharing
set_option maxHeartbeats 7000000

def allowance (t : Bool) (s x y : Int) (q : Nat) : Ledger :=
  let h := 43-x-y
  let b := y+s-q
  let d : Int := if t then 28 else 20
  let k := b-needBits t
  let l := min (3*(q:Int)) (2*(q:Int)+capacity t)
  ⟨32+h+q-b,h,pairCost q,q,(x+y-q)/3,d,l,l+k,6*q+3*k,d+q,2*(d+q)+k,28,2*q+k⟩

def feasible (t : Bool) (s x y : Int) (q : Nat) := rates q (allowance t s x y q)

variable {t : Bool} {gs : List Gate}

theorem within (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 75)
    (low : (absent t gs).length ≤ 12) :
    feasible t (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
  have a := minimumContacts ok fr
  have u := helpCount ok fr
  obtain ⟨p,q⟩ := labelCounts ok.1 fr t
  obtain ⟨b,c⟩ := packLabels ok.1 fr t
  have f := fullBudget ok.1 fr t
  have r := repeatBound ok fr
  have d := reuseBound ok fr
  have fb := fullCharge ok fr
  have k := globalColors ok fr
  obtain ⟨z,z',w⟩ := onEngaged ok.1 fr t
  have j := splitStat t gs
  have small : (engaged t gs (absent t gs)).length ≤ (absent t gs).length :=
    List.length_filter_le _ _
  have g : (absent t gs).length = 7 → ((helpers t gs).map (w7 t gs)).sum ≤ 28 :=
    fun e => packingSeven ok.1 fr e
  refine liftRates _ _ _ (ledgerRates ok.1 fr low (H:=helpers t gs) (List.Subset.refl _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
  all_goals
    simp only [ledger,allowance,repeatRank,incidenceRank,coupledRank,stat,pairCost] at *
    first | omega | (cases t <;> simp only [wide,Bool.false_eq_true,if_true,if_false] at * <;> omega)

#print axioms MC.Reverse.G75.within
end MC.Reverse.G75
