import TrailResult
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}

def masksUnique : Bool := positions.all fun i =>
  positions.all fun j => block i != block j || outputs.all fun x =>
    rest i x == 0 || !singleLane (rest i x) || outputs.all fun y =>
      rest i x != rest j y || x == y

/-- A property of the actual 32 MixColumns masks. Two different outputs
cannot leave the same nonzero single-stripe residue in one block. -/
theorem targetTable :
    ∀ i ∈ positions, ∀ j ∈ positions, block i = block j →
    ∀ x ∈ outputs, ∀ y ∈ outputs, rest i x ≠ 0 → singleLane (rest i x) →
      rest i x = rest j y → x = y := by
  have test : masksUnique := by native_decide
  intro i v j w eq x m y n nz sn g
  have z := List.all_eq_true.mp (List.all_eq_true.mp test _ v) _ w
  have e := (Bool.or_eq_true_iff.mp z).resolve_left (fun a => (bne_iff_ne.mp a) eq)
  have l := Bool.or_eq_true_iff.mp (List.all_eq_true.mp e _ m)
  have b := l.resolve_left (by
    intro k
    rcases Bool.or_eq_true_iff.mp k with u|u
    · exact nz (beq_iff_eq.mp u)
    rw [sn] at u;contradiction)
  exact beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp b _ n)).resolve_left
    (fun a => (bne_iff_ne.mp a) g))

end
end MC.Cut.Strip.Trail
