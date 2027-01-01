import MaskTriples
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Bridge Classical
set_option maxHeartbeats 4000000
noncomputable section
variable {F : List Gate}

/-- The members of this list are only candidates. -/
def fourSets : List (List Nat) := [[0,2,3],[0,3,5],[0,3,6],[0,3,7]]

theorem narrowPaid76 (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (s : Saturated F) : matchesSet (affected F) fourSets ∧ [0,3] ⊆ affected F := by
  have table : ∀ A ∈ eightSets, ¬ A ⊆ [0,5,6] → ¬ A ⊆ [0,6,7] →
      ¬ A ⊆ [0,5,7] → ¬ A ⊆ [3,6,7] → A ∈ fourSets ∧ [0,3] ⊆ A := by native_decide
  obtain ⟨A,a,b,d⟩ := narrowPaid p (by omega) n s
  have t := table A a (fun f => by have := last056 p (b.trans f);omega)
    (fun f => by have := paid067 p s (b.trans f);omega)
    (fun f => by have := paid057 p s (b.trans f);omega)
    (fun f => by have := paid367 p s (b.trans f);omega)
  exact ⟨⟨A,t.1,b,d⟩,t.2.trans d⟩

theorem fourAt95 (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    matchesSet (affected F) fourSets ∧ [0,3] ⊆ affected F :=
  narrowPaid76 p l (at95 p l c).1 (at95 p l c).2.2.2.2.1

theorem oneMoreCharge (p : Valid F) (l : F.length ≤ 76)
    (missing : 0 ∉ affected F ∨ 3 ∉ affected F) :
    96 ≤ routedCost F ∧ 20 + Routes.absent F ≤ Routes.repeats F := by
  have t := Drop.charge95all p (by omega)
  have q : routedCost F ≠ 95 := by
    intro c
    have b := (fourAt95 p l c).2
    exact missing.elim (fun e => e (b (by decide))) (fun e => e (b (by decide)))
  have := Routes.balance F
  omega

#print axioms fourAt95
#print axioms oneMoreCharge
end
end MC.Cut.Strip.Fold.Triad.Physical
