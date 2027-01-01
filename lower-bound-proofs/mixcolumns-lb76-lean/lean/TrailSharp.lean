import TrailFork
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

/-- This example has a genuine split at one charged occurrence, even
when a receiver and its donor count as one block. -/
theorem forkExample : ForkAt Lens.fork 6 (3,Lens.branch) := by
  have w : tableOK Lens.fork := by native_decide
  have p : 3 ∈ positions := by decide
  have d : awayAt 3 6 := by native_decide
  have pl : place Lens.fork (val Lens.branch) 3 = 3 := by simp [place,dropHigh]
  refine ⟨⟨forkEntry.1,forkEntry.2.1,d,by native_decide⟩,
    (3,(0x8080,0x40800040)),(3,(0x40800040,0x808)),
    ⟨by native_decide,?_,d,.inr (by native_decide),pl⟩,
    ⟨by native_decide,?_,d,.inl (by native_decide),pl⟩,by native_decide⟩
  all_goals
    apply List.mem_filter.mpr
    refine ⟨p,?_⟩
    change privateAt Lens.fork 3 _ = true
    rw [←equalDues w p];native_decide

theorem sharpFork :
    (∀ F t a, Valid F → ForkAt F t a → 91 ≤ routedCost F) ∧
    (∃ F t a, Valid F ∧ ForkAt F t a ∧ routedCost F = 91 ∧ F.length = 89) :=
  ⟨fun _ _ _ => forkPrice,_,_,_,forkResult.1,forkExample,forkResult.2.2.1,forkResult.2.1⟩
#print axioms sharpFork

end
end MC.Cut.Strip.Trail
