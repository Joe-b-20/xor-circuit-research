import Drift
import Star
import ForwardSlots

/-! Conditional consequences of the two finite obstructions. The existence
of a short presentation and the incidence hypotheses are mathematical steps
in SIX.md. The pressure and transpose identities are those in Drift. -/
namespace MC.Slots

def ForwardCandidate : Prop :=
  ∃ a xs : Masks, a ∈ digits 5 0 ∧ xs.Sublist (domain 2) ∧ Built addF xs ∧
    localOK a xs = true ∧ 17 ≤ a.sum + xs.length

def TransposeCandidate : Prop :=
  ∃ (xs : Masks) (g : Nat → Tag), xs.Sublist (domain 1) ∧ Independent g xs ∧
    Distance g xs ∧ Flat g xs ∧ 8 ≤ xs.length

theorem forward_six {s : Nat} (extract : s ≤ 5 → ForwardCandidate) : 6 ≤ s := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨a,xs,ha,hx,bi,lo,span⟩ := extract (by omega)
  exact forward_exclusion ha hx bi lo span

theorem transpose_six {s : Nat} (extract : s ≤ 5 → TransposeCandidate) : 6 ≤ s := by
  apply Nat.le_of_not_lt
  intro h
  obtain ⟨xs,g,hx,ind,dist,flat,span⟩ := extract (by omega)
  have := transpose_count hx ind dist flat
  omega

/-- k interior variables, b equations needing a split and c surplus
short helper-helper equations. -/
theorem slot_accounting {m q k b c z : Nat}
    (slots : m = q + k + b) (short : k + c + b ≤ z) (minSlots : 6 ≤ m) :
    6 + c ≤ q + z := by omega

/-- The gain in the paired inequality comes from charging a unit of s
at both the helper fanout bound and the drift identity. -/
theorem paired {G h x y s P e h' x' y' s' P' e' : Nat}
    (fg : G = 32 + h + x + y) (tg : G = 32 + h' + x' + y')
    (fc : 32 + s ≤ 3*h + 2*y' + y) (tc : 32 + s' ≤ 3*h' + 2*y + y')
    (a : e' + G + 2*x' = e + 96 + x + s + P)
    (b : e + G + 2*x = e' + 96 + x' + s' + P')
    (fm : 6 ≤ s) (tm : 6 ≤ s') :
    832 + 4*(s+s') + 3*(P+P') ≤ 12*G ∧ 74 ≤ G ∧
    (G = 76 → s + s' ≤ 20 ∧ P + P' ≤ 10 ∧ 52 ≤ x+x' ∧ h+h'+y+y' ≤ 36) ∧
    (G = 74 → s + s' ≤ 14 ∧ P + P' ≤ 2 ∧ 56 ≤ x+x') := by
  have := MC.Drift.two_steps G x x' e e' s s' P P' a b
  omega

#print axioms MC.Slots.forward_six
#print axioms MC.Slots.transpose_six
#print axioms MC.Slots.slot_accounting
#print axioms MC.Slots.paired
end MC.Slots
