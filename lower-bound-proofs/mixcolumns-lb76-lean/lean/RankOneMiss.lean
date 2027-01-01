import RootCharges
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask}

/-- If all mixed exteriors are equal, each pair of roots is missing.
    Every non-root except at most one child per root can be charged to
    a missing pair whose younger endpoint is that non-root. -/
theorem rankOneExact (p : Reduced F) (w : Window B M)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h) :
    let C := carriers F B M
    C.length + (edges (roots C)).length ≤ 2 * (roots C).length +
      ((edges C).filter (fun e => decide (¬ Linked F M e.1 e.2))).length := by
  let C := carriers F B M
  let D := (edges C).filter (fun e => decide (¬ Linked F M e.1 e.2))
  let R := fun e : Gate × Gate => decide (noParent C e.1)
  have split := (List.filter_append_perm R D).length_eq
  have eq : D.filter R = (edges C).filter (rootCost F M C) := by
    unfold D;rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp [R,rootCost,Bool.and_comm]
  have eh : D.filter (fun e => !R e) = (edges C).filter (nonRootCost F M C) := by
    unfold D;rw [List.filter_filter]
    apply List.filter_congr
    intro e _
    simp [R,nonRootCost,Bool.and_comm]
  rw [List.length_append,eq,eh] at split
  have x := rootsCost p w
  have y := nonRootsCost p u
  have z := (List.filter_append_perm (fun j => decide (noParent C j)) C).length_eq
  rw [List.length_append] at z
  change (roots C).length + _ = C.length at z
  dsimp only at y ⊢
  unfold D at split
  unfold C at split z
  omega

theorem rankOneMiss (p : Reduced F) (w : Window B M)
    (u : ∀ g ∈ carriers F B M, ∀ h ∈ carriers F B M, ext M g = ext M h) :
    (carriers F B M).length ≤ 3 +
      ((edges (carriers F B M)).filter (fun e => decide (¬ Linked F M e.1 e.2))).length := by
  have x := rankOneExact p w u
  dsimp only at x
  let k := (roots (carriers F B M)).length
  have e := edgeLength (roots (carriers F B M))
  have y : 5 * k ≤ k * k + 6 := by
    by_cases t : 5 ≤ k
    · have := Nat.mul_le_mul_right k t;omega
    have d : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases d with h|h|h|h|h <;> rw [h] <;> decide
  unfold k at y
  omega

#print axioms rankOneMiss
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
