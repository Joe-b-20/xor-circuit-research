import ClosureBounds
namespace MC.Next
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500

/- The number of helpers at 76 gates is 44-x-y. Use the two previously
proved ledgers with this count, preserving the gate-count premise. -/
def allowance (t : Bool) (s x y : Int) (q : Nat) : Ledger :=
  let h := 44-x-y
  let b := y+s-q
  let d : Int := if t then 28 else 20
  let k := b-needBits t
  let l := min (3*(q:Int)) (2*(q:Int)+capacity t)
  ⟨32+h+q-b,h,pairCost q,q,(x+y-q)/3,d,l,l+k,6*q+3*k,d+q,2*(d+q)+k,28,2*q+k⟩

def feasible (t : Bool) (s x y : Int) (q : Nat) := rates q (allowance t s x y q)

variable {t : Bool} {gs : List Gate}

theorem basic (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 76)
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

def caps (t : Bool) (s x y : Int) (q : Nat) : Ledger :=
  { allowance t s x y q with p := Five.limit q, b := 2*q }

def passCounts (t : Bool) (s x y : Int) (q : Nat) := PrivateHelper.rates q (caps t s x y q)



theorem extras (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 76)
    (low : (absent t gs).length ≤ 12) :
    passCounts t (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
  have a := minimumContacts ok fr
  have u := helpCount ok fr
  obtain ⟨p,q⟩ := labelCounts ok.1 fr t
  have c := Five.packing ok.1 fr t
  obtain ⟨b,b2⟩ := PrivateHelper.cost ok fr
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
  refine PrivateHelper.liftRates _ _ _ (PrivateHelper.ledgerRates ok.1 fr low (H:=helpers t gs) (List.Subset.refl _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
  all_goals
    simp only [PrivateHelper.book,ledger,caps,allowance,repeatRank,incidenceRank,coupledRank,stat,pairCost] at *
    first | omega | (cases t <;> simp only [wide,Bool.false_eq_true,if_true,if_false] at * <;> omega)


def viable76 (t : Bool) (s x y : Int) (q : Nat) :=
  G75.rankOK t s q && feasible t s x y q && passCounts t s x y q

def sideOK (t : Bool) :=
  (spanI (if t then 6 else 5) (if t then 10 else 9)).all fun s =>
    (spanI (s+23) 44).all fun x =>
      (spanI 0 (44-x)).all fun y =>
        (List.range (s.toNat+1)).all fun q =>
          !viable76 t s x y q ||
          (if t then decide (x = s+23 ∧ (s = 6 → y ≤ 4))
           else decide (s = 9 ∧ x = 32 ∧ y = 0 ∧ q = 9))

theorem finite (t : Bool) : sideOK t = true := by cases t <;> native_decide

theorem large (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 76)
    (hi : score t gs ≤ (if t then 10 else 9)) (high : score t gs + 23 ≤ X gs) :
    if t then X gs = score t gs + 23 ∧ (score t gs = 6 → Y gs ≤ 4)
    else score t gs = 9 ∧ X gs = 32 ∧ Y gs = 0 ∧ (absent t gs).length = 9 := by
  have m := helpCount ok fr
  have y := Y_range gs
  have q := (labelCounts ok.1 fr t).2
  have z : 0 ≤ HH t gs := by unfold HH;omega
  have l : (absent t gs).length ≤ 12 := by split at hi <;> omega
  have k : viable76 t (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
    simp only [viable76,G75.rankNecessary ok fr,basic ok fr n l,extras ok fr n l,Bool.and_self]
  have f := List.all_eq_true.mp (finite t) _ (inSpan (scoreBound ok fr) hi)
  have g := List.all_eq_true.mp f _ (inSpan high (by omega))
  have r := List.all_eq_true.mp g _ (inSpan y.1 (by omega))
  have v := List.all_eq_true.mp r (absent t gs).length (List.mem_range.mpr (by omega))
  cases t <;> simp [k] at v ⊢ <;> omega
end MC.Next
