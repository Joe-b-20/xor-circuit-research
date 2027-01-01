import SpillClosed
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

/-- Three mixed crossings cannot have three different exterior masks.
    The duplicate values must occur in an actual XOR equation. -/
theorem threeMustRepeat (p : Trim.Timely F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x) :
    Pairing F B M := by
  apply Classical.byContradiction;intro no
  have tr := (localDependency p.toLeast w reach n bad).resolve_left no
  have ports := trianglePorts p.toLeast w cap reach n bad no
  have all := propagate (D:=fun x => x &&& M = x) ⟨p.valid.ok,p.shortest⟩ B
    ports (by intro a b s t;bv_decide)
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
        · exact closedThree p w cap tr no m
            (acrossIff.mpr ⟨v,⟨i,r,b,e⟩,z⟩) (u.resolve_left v)
        have h : g ∈ remnant F B := List.mem_filter.mpr ⟨m,by
          change (!decide (val g ∈ stage F ∨ reaches F (complement B) (val g))) = true
          simp [v,z]⟩
        exact all _ h
      right;rcases a with rfl|rfl
      · exact step.1
      exact step.2
  exact bad ((run f l ⟨f,t,.here⟩ (.inr (w.outputs _ ⟨i,r,b,t⟩))).resolve_left n)

theorem distinctNeedFour (p : Trim.Timely F) (w : Window B M)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (sep : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h → g = h) :
    4 ≤ (carriers F B M).length := by
  apply Nat.le_of_not_gt;intro short
  obtain ⟨a,u,b,v,t,s,_⟩ := threeMustRepeat p w (by omega) reach n bad
  exact t (sep a u b v s)

theorem stripeRepeat (p : Trim.Timely F) (s : i ∈ positions)
    (off : ∀ z, target B z → z &&& stripe i = 0)
    (reach : reaches F B x) (n : x ∉ stage F) (hit : x &&& stripe i ≠ 0)
    (cap : (carriers F B (~~~stripe i)).length ≤ 3) :
    ∃ a ∈ carriers F B (~~~stripe i), ∃ b ∈ carriers F B (~~~stripe i),
      a ≠ b ∧ val a &&& stripe i = val b &&& stripe i := by
  obtain ⟨a,u,b,v,d,e,_⟩ := threeMustRepeat p (omitStripe s off) cap reach n
    (fun h => hit (by bv_decide))
  exact ⟨a,u,b,v,d,by unfold ext at e;bv_decide⟩
#print axioms threeMustRepeat
#print axioms distinctNeedFour
#print axioms stripeRepeat
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
