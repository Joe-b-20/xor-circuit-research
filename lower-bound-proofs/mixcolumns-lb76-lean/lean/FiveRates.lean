import PairDeficit
import Envelope
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

/-- Reuse the ledger with p equal to the modified ordered-pair charge. -/
def rates (q : Nat) (a : Ledger) : Bool :=
  decide (
    8*a.n ≤ 20*a.h+a.i+a.v+2*a.g+2*a.p ∧
    (q ≠ 5 → 30*a.n ≤ 90*a.h+8*a.z+a.j+5*a.g+5*a.p) ∧
    12*a.n ≤ 30*a.h+6*a.f+2*a.z+2*a.j+3*a.p ∧
    (q ≠ 5 ∧ q ≠ 6 → 6*a.n ≤ 18*a.h+a.z+a.i+a.g+a.p) ∧
    6*a.n ≤ 18*a.h+2*a.b+2*a.z+a.p ∧
    (q = 7 → 48*a.n ≤ 154*a.h+10*a.z+6*a.i+2*a.w+3*a.g+5*a.p) ∧
    (8 ≤ q → 14*a.n ≤ 46*a.h+a.z+3*a.i+a.g+2*a.p))

def entry (q r u : Nat) : Ledger := { oneRow r u with p := price q u }

theorem rateCheck : ∀ q ∈ List.range 13, ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    rates q (entry q r u) = true := by native_decide

theorem plusRates (q : Nat) (a b : Ledger) (p : rates q a) (s : rates q b) :
    rates q ⟨a.n+b.n,a.h+b.h,a.p+b.p,a.b+b.b,a.f+b.f,a.d+b.d,a.z+b.z,
      a.i+b.i,a.j+b.j,a.m+b.m,a.v+b.v,a.w+b.w,a.g+b.g⟩ := by
  simp only [rates,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

theorem liftRates (q : Nat) (a b : Ledger) (p : rates q a)
    (n : b.n ≤ a.n) (h : a.h ≤ b.h) (pairs : a.p ≤ b.p) (bonus : a.b ≤ b.b)
    (f : a.f ≤ b.f) (_d : a.d ≤ b.d) (z : a.z ≤ b.z) (i : a.i ≤ b.i)
    (j : a.j ≤ b.j) (_m : a.m ≤ b.m) (v : a.v ≤ b.v) (g : a.g ≤ b.g)
    (w : q = 7 → a.w ≤ b.w) :
    rates q b := by
  simp only [rates,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

noncomputable section
variable {t : Bool} {gs : List Gate}
def book (t : Bool) (gs : List Gate) (H : Word) : Ledger :=
  { ledger t gs H with p := bill t gs H }

theorem ledgerRates (wf : wellFormed gs) (fr : Fresh gs) (u : (absent t gs).length ≤ 12)
    {H : Word} (s : H ⊆ helpers t gs) : rates (absent t gs).length (book t gs H) := by
  induction H with
  | nil =>
    simp only [book,bill,ledger,total,allContacts,fullLabels,usedPairs,List.flatMap_nil,List.length_nil,
      List.map_nil,List.sum_nil,rates,decide_eq_true_eq]
    omega
  | cons h H ih =>
    obtain ⟨mh,sub⟩ := List.cons_subset.mp s
    have k : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have r : rCount t gs h ≤ 3 := (repLimit wf fr mh).1
    have a := rateCheck (absent t gs).length (List.mem_range.mpr (by omega))
      (rCount t gs h) (List.mem_range.mpr (by omega)) (uCount t gs h) (List.mem_range.mpr (by omega))
    have b := plusRates _ _ _ a (ih sub)
    have y : ((fullUse t gs h).length : Int) = bonusU (rCount t gs h) (uCount t gs h) := by
      simp only [bonusU,fullUse,rCount,uCount];split <;> simp
    have e : book t gs (h::H) =
        let x := entry (absent t gs).length (rCount t gs h) (uCount t gs h)
        let z := book t gs H
        ⟨x.n+z.n,x.h+z.h,x.p+z.p,x.b+z.b,x.f+z.f,x.d+z.d,x.z+z.z,
          x.i+z.i,x.j+z.j,x.m+z.m,x.v+z.v,x.w+z.w,x.g+z.g⟩ := by
      simp only [book,bill,ledger,entry,oneRow,total_cons,allContacts,fullLabels,usedPairs,List.flatMap_cons,
        List.length_append,List.length_map,orderSize,List.length_cons,List.map_cons,List.sum_cons,
        Int.natCast_add,Int.natCast_one,y,w7,pairCost,rCount,uCount]
      congr 1 <;> omega
    rw [e]
    exact b
end
def caps (t : Bool) (s x y : Int) (q : Nat) : Ledger :=
  { allowance t s x y q with p := limit q }

def passCounts (t : Bool) (s x y : Int) (q : Nat) := rates q (caps t s x y q)

variable {t : Bool} {gs : List Gate}

theorem within (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 75)
    (low : (absent t gs).length ≤ 12) :
    passCounts t (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
  have a := minimumContacts ok fr
  have u := helpCount ok fr
  obtain ⟨p,q⟩ := labelCounts ok.1 fr t
  have c := packing ok.1 fr t
  obtain ⟨b,_⟩ := packLabels ok.1 fr t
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
    simp only [book,ledger,caps,allowance,repeatRank,incidenceRank,coupledRank,stat,pairCost] at *
    first | omega | (cases t <;> simp only [wide,Bool.false_eq_true,if_true,if_false] at * <;> omega)

#print axioms MC.Five.within
end MC.Five
