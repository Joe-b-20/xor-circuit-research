import Innovations
namespace MC.Distance
open MC.Short MC.Sharing
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000

def rot (x : Mask) := (x >>> 8) ^^^ (x <<< 24)
def xtime (x : Mask) :=
  let a := (x >>> 7) &&& 0x01010101
  ((x <<< 1) &&& 0xfefefefe) ^^^ a ^^^ (a <<< 1) ^^^ (a <<< 3) ^^^ (a <<< 4)
def mix (x : Mask) := xtime (x ^^^ rot x) ^^^ rot x ^^^ rot (rot x) ^^^ rot (rot (rot x))
def label (x : Mask) := (x ^^^ rot x) &&& 0x00808080
theorem mixAdd (x y : Mask) : mix (x ^^^ y) = mix x ^^^ mix y := by
  unfold mix xtime rot;unfold Mask at *;bv_decide
theorem labAdd (x y : Mask) : label (x ^^^ y) = label x ^^^ label y := by
  unfold label rot;unfold Mask at *;bv_decide

def pop (x : Mask) : Mask :=
  let a := x - ((x >>> 1) &&& 0x55555555)
  let b := (a &&& 0x33333333) + ((a >>> 2) &&& 0x33333333)
  let c := (b + (b >>> 4)) &&& 0x0f0f0f0f
  let d := c + (c >>> 8)
  (d + (d >>> 16)) &&& 63
theorem far (x : Mask) (h : pop x + pop (mix x) < 12) : label x = 0 := by
  unfold pop mix xtime label rot at *;unfold Mask at *
  bv_decide (config := {timeout := 600})
end MC.Distance
