import ArbitraryMask
namespace MC.Cut.Strip.Fold.Triad.MaskBound
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {M : Mask} {i : Nat}
theorem verified {B : List Nat} {n : Nat} (t : verify M B n = true) : supports M B n := of_decide_eq_true t
theorem cert05 : supports (stripe 0 ||| stripe 5) [1, 5, 6, 9, 13, 14, 17, 21, 22, 25, 0, 8, 16, 30] 30 := verified (by native_decide)

theorem bound05 (p : Valid F) : 30 ≤ (F.filter (Physical.activePair 0 5)).length :=
  boundPair p cert05

theorem cert06 : supports (stripe 0 ||| stripe 6) [1, 6, 7, 9, 14, 17, 22, 25, 0, 8, 16] 27 := verified (by native_decide)

theorem bound06 (p : Valid F) : 27 ≤ (F.filter (Physical.activePair 0 6)).length :=
  boundPair p cert06

theorem cert36 : supports (stripe 3 ||| stripe 6) [3, 4, 6, 11, 12, 14, 15, 19, 20, 22, 23, 28, 7, 31] 30 := verified (by native_decide)

theorem bound36 (p : Valid F) : 30 ≤ (F.filter (Physical.activePair 3 6)).length :=
  boundPair p cert36

theorem cert03 : supports (stripe 0 ||| stripe 3) [1, 3, 4, 9, 11, 12, 17, 19, 20, 25, 28, 0, 8, 16] 30 := verified (by native_decide)

theorem bound03 (p : Valid F) : 30 ≤ (F.filter (Physical.activePair 0 3)).length :=
  boundPair p cert03
end MC.Cut.Strip.Fold.Triad.MaskBound
