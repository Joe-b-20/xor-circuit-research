import FullBudget
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 9000000
set_option maxRecDepth 8000

/-- Columns are contacts, helpers, ordered pairs, missing contacts at full helpers,
full helpers, repeat rank, weighted contacts, two adjusted counts, the new
joint rank, its adjustment, the seven-label packing weight, and the adjusted full-contact count. -/
structure Ledger where
  n : Int
  h : Int
  p : Int
  b : Int
  f : Int
  d : Int
  z : Int
  i : Int
  j : Int
  m : Int
  v : Int
  w : Int
  g : Int

def rates (q : Nat) (a : Ledger) : Bool :=
  decide (
    4*a.n ≤ 10*a.h+a.p+2*a.f+2*a.i ∧
    3*a.n ≤ 7*a.h+a.p+2*a.b+a.m ∧
    6*a.n ≤ 18*a.h+a.p+2*a.b+2*a.i ∧
    (q = 0 → a.n ≤ a.h+a.d) ∧
    6*a.n ≤ 12*a.h+3*a.p+2*a.f+a.j+a.v ∧
    4*a.n ≤ 10*a.h+a.p+2*a.f+2*a.z ∧
    (q = 7 → 240*a.n ≤ 770*a.h+25*a.p+30*a.b+14*a.z+66*a.i+10*a.w) ∧
    6*a.n ≤ 18*a.h+a.p+2*a.b+2*a.z ∧
    8*a.n ≤ 20*a.h+2*a.p+4*a.b+a.i+a.v ∧
    (q ≤ 1 → a.n ≤ 2*a.h+a.f+a.z) ∧
    8*a.n ≤ 20*a.h+2*a.p+4*a.b+a.z+2*a.m ∧
    7*a.n ≤ 23*a.h+a.p+a.b+2*a.z ∧
    8*a.n ≤ 28*a.h+a.p+a.b+2*a.i ∧
    (q = 7 → 48*a.n ≤ 154*a.h+5*a.p+6*a.b+16*a.z+2*a.w) ∧
    8*a.n ≤ 20*a.h+2*a.p+a.i+a.v+2*a.g ∧
    (q = 7 → 10*a.n ≤ 30*a.h+a.p+4*a.i+a.w+a.g))

def oneRow (r u : Nat) : Ledger :=
  let m := extraR r + reuse r u
  ⟨↑(r+u),1,pairCost u,bonusU r u,isFull r u,extraR r,weightedU r u,
    plain r u,joint r u,m,2*m-dark r u,weight7 u,2*bonusU r u-dark r u⟩

theorem rateCheck : ∀ q ∈ List.range 13, ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    rates q (oneRow r u) = true := by native_decide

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
    (w : q = 7 → a.w ≤ b.w) :
    rates q b := by
  simp only [rates,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

noncomputable section
variable {t : Bool} {gs : List Gate}
def ledger (t : Bool) (gs : List Gate) (H : Word) : Ledger :=
  let f := total t gs H
  let d := f (fun r _ => extraR r)
  let m := d + f reuse
  ⟨(allContacts t gs H).length,H.length,(usedPairs t gs H).length,(fullLabels t gs H).length,
    f isFull,d,f weightedU,f plain,f joint,m,2*m-f dark,(H.map (w7 t gs)).sum,
    2*((fullLabels t gs H).length : Int)-f dark⟩

theorem ledgerRates (wf : wellFormed gs) (fr : Fresh gs) (u : (absent t gs).length ≤ 12)
    {H : Word} (s : H ⊆ helpers t gs) : rates (absent t gs).length (ledger t gs H) := by
  induction H with
  | nil =>
    simp only [ledger,total,allContacts,fullLabels,usedPairs,List.flatMap_nil,List.length_nil,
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
    have e : ledger t gs (h::H) =
        let x := oneRow (rCount t gs h) (uCount t gs h)
        let z := ledger t gs H
        ⟨x.n+z.n,x.h+z.h,x.p+z.p,x.b+z.b,x.f+z.f,x.d+z.d,x.z+z.z,
          x.i+z.i,x.j+z.j,x.m+z.m,x.v+z.v,x.w+z.w,x.g+z.g⟩ := by
      simp only [ledger,oneRow,total_cons,allContacts,fullLabels,usedPairs,List.flatMap_cons,
        List.length_append,List.length_map,orderSize,List.length_cons,List.map_cons,List.sum_cons,
        Int.natCast_add,Int.natCast_one,y,w7,pairCost,rCount,uCount]
      congr 1 <;> omega
    rw [e]
    exact b
end
end MC.Reverse
