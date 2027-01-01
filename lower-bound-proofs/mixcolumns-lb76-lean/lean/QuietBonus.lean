import QuietRoots
import PriceThirtyFour

namespace MC.QuietGauge
open Classical
open MC.Cut.Strip.Fold.Triad
set_option maxHeartbeats 2500000
noncomputable section
variable {F : List Gate}

theorem chargedIff (g : Gate) : Exterior.charged g = true ↔ charged activeBits g := by
  simp only [Exterior.charged,Seventh.incoming,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,Exterior.keyZero]
  change (¬key (val g) = 0 ∧ ¬ (¬key (val g) = 0 ∧ (key g.1 = 0 ∨ key g.2 = 0))) ↔ _
  unfold charged key
  grind

/-- Extra savings from an uncharged gate that immediately reads a unique root. -/
def bonus (F : List Gate) (g : Gate) :=
  !Exterior.charged g && decide (vanish F (· ≠ 0) g.1 ∨ vanish F (· ≠ 0) g.2)

private theorem split (F G : List Gate) :
    (G.filter (savings F (· ≠ 0))).length =
      (G.filter Exterior.charged).length + (G.filter (bonus F)).length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    have eq : savings F (· ≠ 0) g = true ↔ Exterior.charged g = true ∨ bonus F g = true := by
      simp only [savings,bonus,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,chargedIff]
      unfold charged key
      grind
    have no : ¬(Exterior.charged g ∧ bonus F g) := by
      simp only [bonus,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true];grind
    grind only [List.length_cons]

/-- Every repeated key and every immediate saving counts against the
    same eight slots at size 76. No depth or freshness conditions. -/
theorem physical (ok : Computes F) (centers : ∀ k, k ≠ 0 → ∃ c, fits F k c) :
    68 + Exterior.over F + (F.filter (bonus F)).length ≤ F.length := by
  have h := allCenters ok centers
  rw [split] at h
  have := Exterior.overCost34 ok
  omega

theorem endpoint (ok : Computes F) (l : F.length ≤ 76)
    (centers : ∀ k, k ≠ 0 → ∃ c, fits F k c) :
    Exterior.over F + (F.filter (bonus F)).length ≤ 8 := by
  have := physical ok centers
  omega

end
end MC.QuietGauge
