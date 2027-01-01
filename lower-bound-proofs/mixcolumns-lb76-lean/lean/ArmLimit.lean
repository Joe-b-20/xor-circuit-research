import ArmBudget
import ArmFour
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
variable {F T : List Gate} {e a : Int}

/-- Four disjoint pair inequalities cannot all be tight. The two
interior triples would force a separate unit of overflow on each side. -/
private theorem block (u a b c d f g h r s : Nat)
    (m : u ≤ 2) (n : a ≤ 2) (l : c ≤ 2) (k : g ≤ 2)
    (x : h+u ≤ 3) (y : b+a ≤ 3) (z : c+f ≤ 3) (w : g+d ≤ 3)
    (j : c+d+f ≤ 4) (i : g+f+d ≤ 4)
    (p : 2 ≤ c → 1 ≤ f → 1 ≤ d → 1 ≤ b → 1 ≤ r)
    (q : 2 ≤ g → 1 ≤ d → 1 ≤ f → 1 ≤ h → 1 ≤ s)
    (o : r+s ≤ 1) : u+a+b+c+d+f+g+h ≤ 11 := by
  apply Nat.le_of_not_gt
  intro high
  have rr := p (by omega) (by omega) (by omega) (by omega)
  have ss := q (by omega) (by omega) (by omega) (by omega)
  omega

theorem lowTotal (s : Stable F T e a) (n : overflowAt false F + overflowAt true T ≤ 1) :
    (rich false F).length + (rich true T).length ≤ 17 := by
  obtain ⟨_,_,p,q⟩ := paired s
  have l := adjacent p (by omega)
  have r := adjacent q (by omega)
  have u := (perPosition p 0).1
  have v := (perPosition q 3).1
  have w := (perPosition p 5).1
  have x := (perPosition q 6).1
  have h : pop false F 5 + pop true T 5 + pop false F 6 ≤ 4 := (triples s 5 (by decide)).1
  have g : pop true T 6 + pop false F 6 + pop true T 5 ≤ 4 := (triples s 5 (by decide)).2
  have b := block (pop false F 0) (pop true T 3) (pop true T 4) (pop false F 5)
    (pop true T 5) (pop false F 6) (pop true T 6) (pop false F 7) _ _
    u v w x (l 7 (by decide)) (r 4 (by decide)) (l 5 (by decide)) (r 6 (by decide))
    h g (fourSites p q 5) (fourSites q p 6) n
  have h1 : pop true T 2 + pop false F 2 + pop true T 1 ≤ 4 := (triples s 1 (by decide)).2
  have h0 := (perPosition q 0).1
  rw [← sumPop p,← sumPop q]
  simp only [sites,if_true,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega

theorem limit76 (s : Stable F T e a) (n : F.length = 76) :
    (rich false F).length ≤ 8 ∧ (rich true T).length ≤ 10 ∧
    (rich false F).length + (rich true T).length ≤ 17 := by
  obtain ⟨i,j⟩ := at76 s n
  exact ⟨i,j,lowTotal s (Island.ordinaryCount s n).2.1⟩
#print axioms MC.Demand.lowTotal
#print axioms MC.Demand.limit76
end MC.Demand
