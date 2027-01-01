import DualTight
import DualProfile
import DualDegree
import DualTotal
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 4100000
set_option maxRecDepth 6200
variable {F T gs : List Gate} {e a : Int}

/-- Simultaneous conditions on the selected pair. No choice of intermediate
values, schedule, or limit on program length has been made here. -/
structure Constraints (F T : List Gate) : Prop where
  forward : ∃ L, Profile false (repeated false F) T L
  transpose : ∃ L, Profile true (repeated true T) F L
  count : (rich false F).length + (rich true T).length ≤ 20
  adjacent : ∀ j, j < 7 → pop false F (j+1) + pop true T j ≤ 3 ∨
    (pop false F j = 0 ∧ pop true T (j+1) = 0)
  uniquePair : ∀ h k l m, Twins false F h k → Twins true T l m → site false h = site true l →
    sameF (duo false h k) = [duo true l m] ∧ sameT (duo true l m) = [duo false h k]
  response : ∀ h k l m, Twins false F h k → Twins true T l m →
    linked (site false h) (site true l) → matched (duo false h k) (duo true l m)
  linearF : ∀ D, Additive D → (∃ x, D x = true) →
    6 ≤ (exposed true D).length ∧ 2 * (exposed true D).length ≤ 3 * mass false F D ∧
      mass false F D % 2 = 0 ∧ 4 ≤ mass false F D ∧
      (mass false F D = 4 → (exposed true D).length = 6)
  linearT : ∀ D, Additive D → (∃ x, D x = true) →
    6 ≤ (exposed false D).length ∧ 2 * (exposed false D).length ≤ 3 * mass true T D ∧
      mass true T D % 2 = 0 ∧ 4 ≤ mass true T D ∧
      (mass true T D = 4 → (exposed false D).length = 6)
  records : ∃ U V, Duality false F T U ∧ Duality true T F V

theorem constraints (s : Stable F T e a) : Constraints F T := by
  obtain ⟨U,V,p,q⟩ := paired s
  exact ⟨profiles p,profiles q,joint s,offset s,fun _ _ _ _ => forced s,
    fun _ _ _ _ v w r => (accepts s v w r).2.2,fun _ => sharp q,fun _ => sharp p,U,V,p,q⟩

def Remaining76 (F T : List Gate) (e a : Int) : Prop :=
  Island.Remaining76 F T e a ∧ Constraints F T

theorem frontier76 (hc : Computes gs) (n : gs.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p⟩ := Island.frontier76 hc n
  exact ⟨F,T,e,a,p,constraints p.1.1⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_⟩
    exact Island.criterion77.mp k ⟨F,T,e,a,p⟩
  intro no gs hc
  apply Nat.le_of_not_gt
  intro s
  exact no (frontier76 hc (by omega))

def Candidate88 (F T : List Gate) (e a : Int) : Prop :=
  Island.Candidate88 F T e a ∧ Constraints F T

theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ gs.length := by
  obtain ⟨F,T,e,a,p,u⟩ := Island.below88 hc n
  exact ⟨F,T,e,a,⟨p,constraints p.1.1⟩,u⟩

/-- The right-hand side is still open. -/
theorem criterion88 :
    MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro k ⟨F,T,e,a,p,_⟩
    exact Island.criterion88.mp k ⟨F,T,e,a,p⟩
  intro no
  refine ⟨upper88,?_⟩
  intro gs hc
  apply Nat.le_of_not_gt
  intro s
  obtain ⟨F,T,e,a,k,_⟩ := below88 hc (by omega)
  exact no ⟨F,T,e,a,k⟩
#print axioms MC.Dual.constraints
#print axioms MC.Dual.frontier76
#print axioms MC.Dual.criterion77
#print axioms MC.Dual.criterion88
end MC.Dual
