import MatchedBounds
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/-- Check whether the difference of the two integer tags falls within
their allowed interval when the forward overflow is p. -/
def possible (p : Int) : Shape → Bool
  | ((s,t,x,r,y,w),_,_) =>
    let delta := 21+s+x-2*r+p
    let A := max 0 ((s+3*x-96)/2+y)
    let E := max 0 ((t+3*r-96)/2+w)
    decide (A-y ≤ delta ∧ delta ≤ w-E)

def casesOn (f b : Bool) := (PrivateHelper.tier 1).filter fun z =>
  (possible 1 z == f && possible 0 z == b)

theorem sizes :
    (casesOn true false).length = 28 ∧ (casesOn false true).length = 59 ∧
    (casesOn true true).length = 79 ∧ (casesOn false false).length = 0 := by native_decide

theorem necessary {F T : List Gate} {e a : Int} (h : Stable F T e a) (n : F.length = 75) :
    possible (overflowAt false F) (shape F T) = true := by
  have f := h.fOdd
  have t := h.tOdd
  have u := h.fTagged
  have v := h.tTagged
  have b := (exactPay h).1
  simp only [shape,possible,decide_eq_true_eq]
  omega

#print axioms MC.Matching.necessary
#print axioms MC.Matching.sizes
end MC.Matching
