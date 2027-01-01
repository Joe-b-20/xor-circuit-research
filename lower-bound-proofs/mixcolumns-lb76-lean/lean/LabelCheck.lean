import RankTwoFull
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Label
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side (Val)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section

/-- Allow every possible high nibble at each of the listed low labels. -/
def pool (T : List Nib) : List Val :=
  MC.Side.targets ++ T.flatMap fun t => (List.range 16).map fun k => BitVec.ofNat 4 k ++ t

/-- Guess a smaller mixed subspace by closing only what is available on this side.
    The candidate is always verified independently by 'blockedAt'. -/
def refineSpace (K : List Val) (S : List Nib) : Nat → List Nib → List Nib
| 0, R => R
| n+1, R =>
  let A := Slice.close K 10 (MC.Side.base ++ K.filter fun t => R.contains (t.extractLsb' 0 4))
  let B := S.filter fun t => R.contains t || (A.any fun v => v.extractLsb' 0 4 == t) ||
    R.any fun r => R.contains (r ^^^ t)
  if R == B then R else refineSpace K S n B

def stopped (K : List Val) (S : List Nib) :=
  Slice.blockedAt K S S || Slice.blockedAt K S (refineSpace K S 10 [0])

def standard : List Nib := [1,2,4,8,3,6,12,9,14,13,11,7]

theorem oneCheck : ∀ a ∈ standard, ∀ S ∈ Slice.spaces, stopped (pool [a]) S = true := by
  native_decide


end
end MC.Cut.Strip.Fold.Triad.TwoGap.Label
