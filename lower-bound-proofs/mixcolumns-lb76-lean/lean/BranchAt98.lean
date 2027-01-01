import FlatWindows
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem fiveOfThree {L : List Nat} (u : twoOf L 0 3 7) (d : [2,5,6] ⊆ L) : 5 ≤ L.length := by
  have h : 2 ∈ L ∧ 5 ∈ L ∧ 6 ∈ L := by simpa using d
  rcases u with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact subLen (show [0,3,2,5,6].Nodup by decide) (ys:=L) (by simp [a,b,h.1,h.2.1,h.2.2])
  · exact subLen (show [0,7,2,5,6].Nodup by decide) (ys:=L) (by simp [a,b,h.1,h.2.1,h.2.2])
  exact subLen (show [3,7,2,5,6].Nodup by decide) (ys:=L) (by simp [a,b,h.1,h.2.1,h.2.2])

theorem exactFour (ok : Computes F) (l : F.length ≤ 76) (c : routedCost F ≤ 98) :
    (affected F).length = 4 ∧ 2 ∈ branchBlocks F ∧ (branchBlocks F).length ≤ 2 := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have a := triangleFour ok l
  have b := Trail.pressure p
  have sat (h : 98 ≤ 88 + 2 * (affected F).length + (branchBlocks F).length) :
      2 ∈ branchBlocks F :=
    QuietRoutes.planBranchTwo ok l (QuietRoutes.planOfSat (equalityCase p (by omega)))
  have n : (affected F).length = 4 := by
    by_cases u : (affected F).length ≤ 4
    · omega
    have := List.length_pos_of_mem (sat (by omega))
    omega
  refine ⟨n,?_,by omega⟩
  rcases LocalWindows.forkOrThree ok l with v|v|v
  · exact v
  · have t : 2 ≤ (branchBlocks F).length :=
      subLen (show [5,6].Nodup by decide) (ys:=branchBlocks F) (by simp [v.1,v.2])
    exact sat (by omega)
  have := fiveOfThree (triangles76 ok l).1 v
  omega

theorem cleanShort (ok : Computes F) (l : F.length ≤ 76) (c : routedCost F ≤ 98) :
    5 ∈ affected F ∧ Clean F [6] ∨ 6 ∈ affected F ∧ Clean F [5] := by
  obtain ⟨n,t,_⟩ := exactFour ok l c
  obtain ⟨a,b⟩ := triangles76 ok l
  have u : 2 ∈ affected F := (List.mem_filter.mp t).1
  have one : 5 ∈ affected F ∨ 6 ∈ affected F := by
    rcases b with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩
    · exact .inl h
    · exact .inr h
    exact .inl h
  have r (h : 5 ∈ affected F) (k : 6 ∈ affected F) : False := by
    have := fiveOfThree a (by simp [u,h,k])
    omega
  rcases one with h|k
  · exact .inl ⟨h,cleanOf F (by decide) (List.Subset.refl _) (by simpa using r h)⟩
  exact .inr ⟨k,cleanOf F (by decide) (List.Subset.refl _) (by simpa using (fun h => r h k))⟩

theorem oneAt97 (ok : Computes F) (l : F.length ≤ 76) (c : routedCost F = 97) :
    Saturated F ∧ branchBlocks F = [2] ∧
    (5 ∈ affected F ∧ Clean F [6] ∨ 6 ∈ affected F ∧ Clean F [5]) := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨n,t,_⟩ := exactFour ok l (by omega)
  have := List.length_pos_of_mem t
  have := Trail.pressure p
  have e : (branchBlocks F).length = 1 := by omega
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp e
  refine ⟨equalityCase p (by omega),?_,cleanShort ok l (by omega)⟩
  rw [h] at t ⊢
  rw [List.mem_singleton.mp t]

theorem unbranched99 (ok : Computes F) (l : F.length ≤ 76) (z : 2 ∉ branchBlocks F) :
    99 ≤ routedCost F := by
  apply Nat.le_of_not_gt;intro c
  exact z (exactFour ok l (by omega)).2.1
end
end MC.Cut.Strip.Fold.Triad.Core
