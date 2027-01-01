import PathHoles
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 7200000
set_option maxRecDepth 7500

/-- Helper counts. The last six fields are ordered so that a larger
value relaxes every inequality. In particular 'neg' denotes a negation. -/
structure Sheet where
  n : Int
  h : Int
  f : Int
  z : Int
  negR : Int
  negOwner : Int
  five : Int
  pairs : Int
  negJ : Int
  negB : Int

def tests (q : Nat) (a : Sheet) := decide (
    4*a.n ≤ 10*a.h+2*a.f+2*a.z+a.five+2*a.negB ∧
    4*a.n ≤ 10*a.h+2*a.f+2*a.z+a.pairs+4*a.negJ ∧
    6*a.n ≤ 18*a.h+3*a.z+2*a.negOwner+a.five ∧
    6*a.n ≤ 18*a.h+3*a.z+2*a.negOwner+a.pairs+2*a.negB ∧
    (7 ≤ q → 6*a.n ≤ 18*a.h+3*a.z+2*a.negOwner+a.five+2*a.negB) ∧
    (8 ≤ q → 20*a.n ≤ 64*a.h+8*a.z+6*a.negOwner+3*a.five+6*a.negB) ∧
    (9 ≤ q → 16*a.n ≤ 56*a.h+5*a.z+4*a.negR+3*a.negOwner+2*a.five) ∧
    (6 ≤ q → 14*a.n ≤ 46*a.h+5*a.z+3*a.negOwner+2*a.five+14*a.negJ))

def entry (q r u : Nat) : Sheet :=
  ⟨r+u,1,isFull r u,weightedU r u,-dark r u,-PrivateHelper.eligible r u,
   Five.price q u,pairCost u,-emptyRow r u,-Dense.budget r u⟩

theorem localChecks : ∀ q ∈ List.range 13, ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    tests q (entry q r u) = true := by native_decide

def plus (a b : Sheet) : Sheet :=
  ⟨a.n+b.n,a.h+b.h,a.f+b.f,a.z+b.z,a.negR+b.negR,a.negOwner+b.negOwner,
    a.five+b.five,a.pairs+b.pairs,a.negJ+b.negJ,a.negB+b.negB⟩

theorem sumChecks {q : Nat} {a b : Sheet} (p : tests q a) (k : tests q b) :
    tests q (plus a b) := by
  simp only [tests,decide_eq_true_eq,plus] at *
  repeat' apply And.intro
  all_goals omega

theorem larger {q : Nat} (a b : Sheet) (p : tests q a)
    (n : b.n ≤ a.n) (h : a.h ≤ b.h) (f : a.f ≤ b.f) (z : a.z ≤ b.z)
    (r : a.negR ≤ b.negR) (o : a.negOwner ≤ b.negOwner) (v : a.five ≤ b.five)
    (k : a.pairs ≤ b.pairs) (j : a.negJ ≤ b.negJ) (u : a.negB ≤ b.negB) :
    tests q b := by
  simp only [tests,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

noncomputable section
variable {t : Bool} {gs : List Gate} {H : Word}

def costs (t : Bool) (gs : List Gate) (H : Word) : Sheet :=
  ⟨(allContacts t gs H).length,H.length,total t gs H isFull,total t gs H weightedU,
    -total t gs H dark,-total t gs H PrivateHelper.eligible,Five.bill t gs H,
    (usedPairs t gs H).length,-total t gs H emptyRow,-total t gs H Dense.budget⟩

theorem summed (wf : wellFormed gs) (fr : Fresh gs) (low : (absent t gs).length ≤ 12)
    (sub : H ⊆ helpers t gs) : tests (absent t gs).length (costs t gs H) := by
  induction H with
  | nil =>
    simp only [costs,Five.bill,total,allContacts,usedPairs,List.flatMap_nil,List.length_nil,
      List.map_nil,List.sum_nil,tests,decide_eq_true_eq]
    omega
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have l : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
    have r : rCount t gs h ≤ 3 := (repLimit wf fr m).1
    have a := localChecks (absent t gs).length (List.mem_range.mpr (by omega))
      (rCount t gs h) (List.mem_range.mpr (by omega)) (uCount t gs h) (List.mem_range.mpr (by omega))
    have e : costs t gs (h::H) =
        plus (entry (absent t gs).length (rCount t gs h) (uCount t gs h)) (costs t gs H) := by
      simp only [costs,Five.bill,entry,plus,total_cons,allContacts,usedPairs,List.flatMap_cons,
        List.length_append,List.length_map,orderSize,List.length_cons,Int.natCast_add,
        Int.natCast_one,pairCost,rCount,uCount]
      congr 1 <;> omega
    rw [e];exact sumChecks a (ih s)
end
#print axioms MC.Ten.summed
end MC.Ten
