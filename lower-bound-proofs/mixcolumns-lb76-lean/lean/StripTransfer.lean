import StripBack
namespace MC.Cut.Strip.Back
open MC.Cut.Strip.Kind Edge
set_option maxHeartbeats 3100000
set_option maxRecDepth 7000
def bonusSet : List Dict := [21,133,145,148]
def nearSet := labels ++ bonusSet
def gap (s : Dict) := cost s - L diag s
theorem classify : ∀ s : Dict,
    (gap s + 2 ≤ X endB s → s ∈ nearSet) ∧
    (gap s + 2 ≤ X innerB s → s ∈ labels) ∧
    (s ∈ nearSet → X nearA s + 2 ≤ L diag s) := by native_decide
theorem fourMore : ∀ x ∈ bonusSet, ∀ y ∈ labels,
    certified (limit x y) 4 nextBit = true := by native_decide

structure Data (x v h r : Dict) (q e : Nat) where
  a : Nat
  b : Nat
  c : Nat
  size : a+b+c+cost r ≤ q+4
  af : 9 ≤ a + (L diag x + R diag r)
  bf : 5 ≤ b + (L step v + R step r)
  cf : e ≤ c
  ae : 10 ≤ a + (X endA x + Y endA r)
  be : 6 ≤ b + (X endB v + Y endB r)
  ai : 9 ≤ a + (X nearA x + Y nearA r)
  bi : 5 ≤ b + (X innerB v + Y innerB r)
  ax : 72 + miss false x r ≤ 8*a + fine false false x + fine true false r
  bx : 56 + miss true v r ≤ 8*b + fine false true v + fine true true r
  cx : e = 3 → 24 + miss true h r ≤ 8*c
  special : e = 3 → h ∈ bonusSet → r ∈ labels → 4 ≤ c

variable {x v h r : Dict} {q e : Nat}

def Equal (x v : Dict) (q e : Nat) := q + 4 + L diag x + gap v = 14 + e

theorem base (z : Data x v h r q e) :
    14 + e ≤ q + 4 + L diag x + L step v := by
  have m := (budgets r).2.2.2.2.1
  have a := z.af;have b := z.bf;have c := z.cf;have d := z.size
  omega

theorem last (z : Data x v h r q e) (m : Equal x v q e) (t : L diag x = cost x) :
    v ∈ nearSet := by
  have a := z.ae;have b := z.be;have c := z.cf;have d := z.size
  have l := (lefts x).1;have u := (rights r).1
  apply (classify v).1
  unfold Equal at m;omega

theorem move (z : Data x v h r q e) (m : Equal x v q e) (t : x ∈ nearSet) :
    v ∈ labels ∧ r ∈ labels := by
  have a := z.ai;have b := z.bi;have c := z.cf;have d := z.size;have f := z.bf
  have l := (classify x).2.2 t
  have u := (rights r).2.1
  have w := (rights r).2.2.2.2
  have y : L step v ≤ gap v := by have u := (budgets v).2.2.2.2.2.2.2.1;unfold gap;omega
  unfold Equal at m
  exact ⟨(classify v).2.1 (by omega),inList (by omega)⟩

theorem links (z : Data x v h r q e) (m : Equal x v q e) :
    miss false x r = 0 ∧ miss true v r = 0 ∧
    (e = 3 → miss true h r = 0 ∧ (r ∈ labels → h ∉ bonusSet)) := by
  have u := (budgets r).2.2.2.2.1
  have y : L step v ≤ gap v := by have b := (budgets v).2.2.2.2.2.2.2.1;unfold gap;omega
  have a := z.af;have b := z.bf;have c := z.cf;have d := z.size
  unfold Equal at m
  refine ⟨?_,?_,?_⟩
  · by_cases t : x ∈ labels ∧ r ∈ labels
    · have l := (sameOnLabels x t.1 r t.2).1;have k := z.ax;omega
    simp [miss,t]
  · by_cases t : v ∈ labels ∧ r ∈ labels
    · have l := (sameOnLabels v t.1 r t.2).2;have k := z.bx;omega
    simp [miss,t]
  intro k
  exact ⟨by have := z.cx k;omega,fun r' h' => by have := z.special k h' r';omega⟩
end MC.Cut.Strip.Back
