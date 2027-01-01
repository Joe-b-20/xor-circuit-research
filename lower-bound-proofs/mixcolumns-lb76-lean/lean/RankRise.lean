import QuietFour
import JointTen
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem rankRise (p : Valid F) (c : Clean F [5,6,7]) (l : F.length ≤ 76) :
    12 ≤ fees F ∧ (bank F).length + (if Joint.paid F 4 = 0 then 0 else 1) ≤ 2 ∧
    (2 ∈ affected F → 2 ∈ branchBlocks F) := by
  have a := arbitraryClean p c
  have b := joint26 p
  have r := joint37 p
  have f : 12 ≤ fees F := by
    apply Nat.le_of_not_gt;intro h
    have := fourAtEleven p c (by omega)
    omega
  unfold LastPressure.pressure at a
  unfold fees at f
  refine ⟨f,by omega,?_⟩
  intro m
  apply Classical.byContradiction;intro z
  have := fourForFree p c m z
  omega

theorem anyRouting76 (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) :
    12 ≤ fees F ∧ 2 ∈ branchBlocks F ∧
      Joint.paid F 1 + Joint.paid F 2 + spareCount F [5,6,7] 2 +
        (if Joint.paid F 4 = 0 then 0 else 1) ≤ 2 := by
  have k : affected F ⊆ [0,2,3] := by rw [s];decide
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) k (by decide)
  obtain ⟨u,v,w⟩ := rankRise p c l
  refine ⟨u,w (by simp [s]),?_⟩
  unfold bank spare at v
  simp only [List.length_map,List.length_append] at v
  exact v
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
