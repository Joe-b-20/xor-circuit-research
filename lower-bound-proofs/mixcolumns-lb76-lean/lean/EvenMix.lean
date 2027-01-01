import EvenLiftSide
import MixedFive
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint MC.Reverse Routes Exterior
open Triple (act)
open Seventh (highOnly)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem mixedAt33 (p : Valid F) (n : (F.filter Exterior.charged).length ≤ 33) :
    1 ≤ (M F 0 3).length := by
  have cap : (F.filter charged).length ≤ over F + 33 := by omega
  have lo : 12 ≤ (F.filter Triple.helper).length := by
    apply Nat.le_of_not_gt
    intro h
    have := elevenSubmitted p.ok (by omega)
    omega
  have d := n
  rw [split_charge] at d
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := highFour p
  have hi : (F.filter highOnly).length ≤ 6 := by omega
  apply Nat.le_of_not_gt
  intro h
  have m : (M F 0 3).length = 0 := by omega
  by_cases w : ∃ e ∈ wires F, ¬act e ∧ nib 7 e ≠ 0 ∧ odd e = false
  · obtain ⟨e,t,a,j,o⟩ := w
    have := isolatedFourteenEven p hi o (sameEvenAt33 p.ok cap t a j o) m
    omega
  have := isolatedFourteenEven (E:=0) p hi (by decide)
    (fun y my a o j => (w ⟨y,my,a,j,o⟩).elim) m
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
