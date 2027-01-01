import Complete94

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Footprint Routes

/-- Both operands and the result have a nonzero projection on stripe i. -/
def internal (i : Nat) (g : Gate) : Bool :=
  decide ((g.1 &&& stripe i) ≠ 0) && decide ((g.2 &&& stripe i) ≠ 0) &&
    decide ((val g &&& stripe i) ≠ 0)

/-- Each of eight different projected output patterns has a first
producer with two nonzero projected operands. -/
theorem eight {F : List Gate} {i : Nat} (p : Valid F) (s : i ∈ positions) :
    8 ≤ (F.filter (internal i)).length := by
  have fresh := freshPatterns (i := i) true (List.mem_range.mp s)
  have count := (Footprint.project i).need (asRun p.ok) fresh
  rw [(Footprint.matrix true i s).2.2.1] at count
  exact count

end MC.Cut.Strip.Fold.Triad.Physical
