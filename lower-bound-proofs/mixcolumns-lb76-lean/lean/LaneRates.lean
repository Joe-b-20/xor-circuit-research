import LanePrices
import ExclusiveCharge
import PairDeficit
import Envelope
namespace MC.Lane
open MC.PrivateHelper MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

/-- p counts adjusted ordered pairs, j counts all ordered pairs.
b and g are the two owner charges. d and w charge full helpers together
with weighted missing contacts before and after the dark adjustment. -/
def rates (q : Nat) (a : Ledger) : Bool :=
  decide (
    16*a.n ≤ 46*a.h+3*a.p+3*a.b+a.g+2*a.w ∧
    4*a.n ≤ 10*a.h+a.f+a.p+a.w ∧
    4*a.n ≤ 10*a.h+a.j+a.f+a.d ∧
    (q ≠ 5 ∧ q ≠ 6 → 6*a.n ≤ 18*a.h+a.p+a.b+a.g+a.i) ∧
    6*a.n ≤ 12*a.h+3*a.j+a.f+a.v+a.w ∧
    6*a.n ≤ 12*a.h+3*a.j+a.f+2*a.m+a.d ∧
    6*a.n ≤ 18*a.h+a.p+2*a.b+a.z)

def entry (q r u : Nat) : Ledger :=
  { oneRow r u with p := Five.price q u, b := adjusted r u, g := adjustedDark r u, j := pairCost u, d := 2*weightedU r u+isFull r u, w := 2*plain r u+isFull r u }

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
    (f : a.f ≤ b.f) (d : a.d ≤ b.d) (z : a.z ≤ b.z) (i : a.i ≤ b.i)
    (j : a.j ≤ b.j) (m : a.m ≤ b.m) (v : a.v ≤ b.v) (g : a.g ≤ b.g)
    (w : a.w ≤ b.w) :
    rates q b := by
  simp only [rates,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

noncomputable section
variable {t : Bool} {gs : List Gate}
def book (t : Bool) (gs : List Gate) (H : Word) : Ledger :=
  let f := total t gs H
  { ledger t gs H with p := Five.bill t gs H, b := total t gs H adjusted, g := f adjustedDark, j := (usedPairs t gs H).length, d := 2*f weightedU+f isFull, w := 2*f plain+f isFull }

theorem ledgerRates (wf : wellFormed gs) (fr : Fresh gs) (u : (absent t gs).length ≤ 12)
    {H : Word} (s : H ⊆ helpers t gs) : rates (absent t gs).length (book t gs H) := by
  induction H with
  | nil =>
    simp only [book,Five.bill,ledger,total,allContacts,fullLabels,usedPairs,List.flatMap_nil,List.length_nil,
      List.map_nil,List.sum_nil,rates,decide_eq_true_eq]
    omega
  | cons h H ih =>
    obtain ⟨mh,sub⟩ := List.cons_subset.mp s
    have k : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have r : rCount t gs h ≤ 3 := (repLimit wf fr mh).1
    have a := rateCheck (absent t gs).length (List.mem_range.mpr (by omega))
      (rCount t gs h) (List.mem_range.mpr (by omega)) (uCount t gs h) (List.mem_range.mpr (by omega))
    have b := plusRates _ _ _ a (ih sub)
    have e : book t gs (h::H) =
        let x := entry (absent t gs).length (rCount t gs h) (uCount t gs h)
        let z := book t gs H
        ⟨x.n+z.n,x.h+z.h,x.p+z.p,x.b+z.b,x.f+z.f,x.d+z.d,x.z+z.z,
          x.i+z.i,x.j+z.j,x.m+z.m,x.v+z.v,x.w+z.w,x.g+z.g⟩ := by
      simp only [book,Five.bill,ledger,entry,oneRow,total_cons,allContacts,fullLabels,usedPairs,List.flatMap_cons,
        List.length_append,List.length_map,orderSize,List.length_cons,List.map_cons,List.sum_cons,
        Int.natCast_add,Int.natCast_one,w7,pairCost,rCount,uCount]
      congr 1 <;> omega
    rw [e]
    exact b
end
def caps (t : Bool) (s x y : Int) (q : Nat) : Ledger :=
  let k := y+s-q-needBits t
  { allowance t s x y q with p := Five.limit q, b := 2*q, j := pairCost q, z := 2*q+limitS t, i := 2*q+limitS t+k, d := 4*q+limitF t, w := 4*q+limitF t+2*k }

def passCounts (t : Bool) (s x y : Int) (q : Nat) := rates q (caps t s x y q)

variable {t : Bool} {gs : List Gate}

theorem within (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 75)
    (smallP : overflowAt t gs ≤ 1) (low : (absent t gs).length ≤ 12) :
    passCounts t (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
  have a := minimumContacts ok fr
  have u := helpCount ok fr
  obtain ⟨p,q⟩ := labelCounts ok.1 fr t
  have c := Five.packing ok.1 fr t
  obtain ⟨b,b2⟩ := cost ok fr
  have f := fullBudget ok.1 fr t
  have r := repeatBound ok fr
  have d := reuseBound ok fr
  have fb := packLabels ok.1 fr t
  have pr := prices ok fr smallP
  dsimp only at pr
  have k := globalColors ok fr
  obtain ⟨z,z',w⟩ := onEngaged ok.1 fr t
  have j := splitStat t gs
  have small : (engaged t gs (absent t gs)).length ≤ (absent t gs).length :=
    List.length_filter_le _ _
  refine liftRates _ _ _ (ledgerRates ok.1 fr low (H:=helpers t gs) (List.Subset.refl _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [book,ledger,caps,allowance,repeatRank,incidenceRank,coupledRank,stat,pairCost] at *
    first | omega | (cases t <;> simp only [wide,Bool.false_eq_true,if_true,if_false] at * <;> omega)

#print axioms MC.Lane.within
end MC.Lane
