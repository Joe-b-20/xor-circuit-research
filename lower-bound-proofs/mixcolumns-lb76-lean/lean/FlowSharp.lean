import FlowResult
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

theorem forkEntry : Lens.entry Lens.fork 6 3 Lens.branch := by
  have w : tableOK Lens.fork := by native_decide
  refine ⟨by native_decide,?_,by native_decide,.inl ⟨by native_decide,by native_decide⟩⟩
  apply List.mem_filter.mpr
  exact ⟨by decide,by rw [←equalDues w (by decide : 3 ∈ positions)];native_decide⟩

/-- The 91 lower bound is attained in the routed metric with an
outside bit carried into the region at just one physical gate. -/
theorem sharpThree :
    (∀ F t i h, Valid F → Pivot F t h → Lens.entry F t i h → 91 ≤ routedCost F) ∧
    (∃ F t i h, Valid F ∧ Pivot F t h ∧ Lens.entry F t i h ∧ routedCost F = 91) := by
  obtain ⟨a,_,c,_,_,_,q,_⟩ := forkResult
  exact ⟨fun _ _ _ _ => three,_,_,_,_,a,q,forkEntry,c⟩
#print axioms sharpThree
end MC.Cut.Strip.Flow
