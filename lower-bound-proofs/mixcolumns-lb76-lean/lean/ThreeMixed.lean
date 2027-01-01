import SmallMix
import SpillPorts
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

theorem closedCross (p : Valid F) (w : Window B M) (s : ShortPatterns F)
    (cap : (carriers F B M).length ≤ 2) (pair : Pairing F B M)
    (m : g ∈ F) (t : across F whole B g) (l : val g &&& M = val g) :
    g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
  have nz := acrossNonzero p t
  by_cases y : g.1 &&& M = g.1
  · exact ⟨y,by unfold val at l;bv_decide⟩
  exfalso
  by_cases z : g.1 &&& M = 0
  · have u : g.2 &&& M ≠ g.2 := by unfold val at l;bv_decide
    have v : g.2 &&& M ≠ 0 := by unfold val at l nz;bv_decide
    obtain ⟨a,h,e,_⟩ := mixedParent p w m t (.inr rfl) u v
    exact noCleanChild p w s cap pair m t l h (y:=g.1) (.inr ⟨rfl,e.symm⟩)
  obtain ⟨a,h,e,_⟩ := mixedParent p w m t (.inl rfl) y z
  exact noCleanChild p w s cap pair m t l h (y:=g.2) (.inl ⟨e.symm,rfl⟩)

/-- Even arbitrarily many shared gates on just one side of the input
    window cannot replace the three distinct mixed gates. -/
theorem threeMixed (p : Least F) (s : ShortPatterns F) (w : Window B M)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x) :
    3 ≤ (carriers F B M).length := by
  apply Nat.le_of_not_gt
  intro short
  have cap : (carriers F B M).length ≤ 2 := by omega
  have pair := (rigidPair p w reach n bad cap).2.1
  obtain ⟨i,r,b,f,t,l⟩ := reach
  have run (z) (d : Leads F x z) (e : path F i z)
      (u : z ∈ stage F ∨ z &&& M = z) : x ∈ stage F ∨ x &&& M = x := by
    induction d with
    | here => exact u
    | @via y g l m a ih =>
      apply ih (Routes.pathParent m a e)
      by_cases v : val g ∈ stage F
      · obtain ⟨j,k⟩ := (stageInfo p.valid.fr).2.2.2.1 _ m v
        left;rcases a with rfl|rfl
        · exact j
        exact k
      have step : g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
        by_cases z : reaches F (complement B) (val g)
        · exact closedCross p.valid w s cap pair m
            (acrossIff.mpr ⟨v,⟨i,r,b,e⟩,z⟩) (u.resolve_left v)
        have h : g ∈ remnant F B := List.mem_filter.mpr ⟨m,by
          change (!decide (val g ∈ stage F ∨ reaches F (complement B) (val g))) = true
          simp [v,z]⟩
        have k := internalLocal p w cap h
        exact ⟨k.1,k.2.1⟩
      right;rcases a with rfl|rfl
      · exact step.1
      exact step.2
  exact bad ((run f l ⟨f,t,.here⟩ (.inr (w.outputs _ ⟨i,r,b,t⟩))).resolve_left n)

/-- There must be at least three *different* shared gates mixing a
    specified foreign stripe with the remaining input coordinates. -/
theorem threeForStripe (p : Least F) (s : ShortPatterns F) (v : i ∈ positions)
    (off : ∀ z, target B z → z &&& stripe i = 0)
    (reach : reaches F B x) (n : x ∉ stage F) (hit : x &&& stripe i ≠ 0) :
    3 ≤ (carriers F B (~~~stripe i)).length :=
  threeMixed p s (omitStripe v off) reach n (by bv_decide)

#print axioms threeForStripe
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
