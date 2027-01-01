import ThreeLight
import FourClosure

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior ShortCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- In each of the three remaining profiles, four helpers must cover eight
    outputs. The parity obstruction closes the high projection. Counting
    three disjoint sets of gates then gives at least 22 + 49 + 6 gates. -/
theorem noLowBudget (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F) : ¬LowBudget F := by
  intro b
  have t := tightPlan p.ok l s
  have pr := budgetProfiles p l s b
  have facts : (F.filter (outside F)).length = 4 ∧ (direct F).length = 0 ∧
      (Exterior.captured F Exterior.shortRows).length = 0 := by
    have sn := countNoise F
    simp only [profile,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pr
    rcases pr with h|h|h <;> omega
  obtain ⟨c,d,u⟩ := facts
  have q := fedReadyBound p s t.feed
  have r := t.stage
  have z : ZeroStage F := by unfold ZeroStage; omega
  have m := closedHigh p z d u c (budgetSig p l s b)
  have := separateHigh p m
  have := t.pure.1
  have := t.incoming.1
  have := t.charge
  have := Exterior.visiblePartition F
  omega

/-- This needs no hypothesis about the shape or number of routes.
    Some quiet helper mixing the low and high stripes is used in the
    computation of output group 2 itself. -/
theorem mixedSeen (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F) :
    ∃ g ∈ F.filter (mixed F), usedAt F 2 (val g) := by
  apply Classical.byContradiction
  intro n
  apply noLowBudget p l s
  apply localBudget p s
  intro x w a q v
  apply Classical.byContradiction
  intro d
  have u : seeAt 2 x ≠ 0 := by
    rw [seeAt,show Lens.window 2 = TwoHoles.in12 by decide]
    exact v
  obtain ⟨g,t,rfl⟩ := LowFacts.mixedWire p w q d u
  exact n ⟨g,t,a⟩

def mixedProfiles : List Profile := [
  (0,15,2,1,3,0,1),
  (0,15,2,1,4,0,0),
  (0,15,2,2,3,0,0),
  (0,16,2,1,3,1,0)]

theorem planFour (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ∈ mixedProfiles := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have ne : (noisyCodes F).length ≠ 0 := fun n => noLowBudget p l s (emptyBudget p s n)
  have a := planEleven ok l s
  simp only [profiles11,mixedProfiles,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  rcases a with h|h|h|h|h|h|h|h|h|h|h
  all_goals first | exact .inl h | exact .inr (.inl h) | exact .inr (.inr (.inl h)) |
      exact .inr (.inr (.inr h)) | skip
  all_goals
    simp only [profile,Prod.mk.injEq] at h
    exact (ne h.2.2.2.1).elim

theorem planTransfers (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F) :
    over F = 0 ∧ (F.filter pure2).length = 2 ∧
      (F.filter Seventh.incoming).length ≤ 8 + (F.filter UpperInputs.hit).length := by
  have r := planFour p.ok l s
  simp only [mixedProfiles,List.mem_cons,List.not_mem_nil,or_false,profile,Prod.mk.injEq] at r
  have a : over F = 0 ∧ (F.filter pure2).length = 2 := by omega
  refine ⟨a.1,a.2,?_⟩
  have b : ¬9 + (F.filter UpperInputs.hit).length ≤ (F.filter Seventh.incoming).length :=
    fun h => noLowBudget p l s (fun _ _ => h)
  omega

#print axioms planFour
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
