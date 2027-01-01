import WrapProof
namespace MC.Cut.Strip.Fold.Triad.Wrap
set_option maxHeartbeats 0
theorem certified : scan 4 known = true := by native_decide
theorem lower (H : List Val) (w : ∀ t ∈ targets, Reach H t) : 5 ≤ H.length :=
  lowerOfScan certified H w
#print axioms lower
end MC.Cut.Strip.Fold.Triad.Wrap
