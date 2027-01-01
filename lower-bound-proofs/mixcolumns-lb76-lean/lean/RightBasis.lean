import TwelveRotate
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

def evenLabel (x : Nib) :=
  x == 3 || x == 5 || x == 6 || x == 9 || x == 10 || x == 12 || x == 15

def rich (a b c d : Nib) := evenLabel a && evenLabel b && evenLabel c && evenLabel d &&
  a != b && a != c && a != d && b != c && b != d && c != d

def base3 (u v w : V) := Twelve.diag u && Twelve.diag v && Twelve.diag w &&
    u != v && u != w && v != w && u ^^^ v != w

def dot (a b c d : Nib) (u v w z : V) (i : Nat) :=
  (if a.getLsbD i then u else 0) ^^^ (if b.getLsbD i then v else 0) ^^^
  (if c.getLsbD i then w else 0) ^^^ (if d.getLsbD i then z else 0)

theorem basis4 (a b c d : Nib) (u v w z : V) (no : ¬rich a b c d)
    (p0 : dot a b c d u v w z 0 = 51)
    (p1 : dot a b c d u v w z 1 = 102)
    (p2 : dot a b c d u v w z 2 = 76)
    (p3 : dot a b c d u v w z 3 = 25) :
    base3 u v w ∨ base3 u v z ∨ base3 u w z ∨ base3 v w z ∨
    base3 (u ^^^ v) w z ∨ base3 (u ^^^ w) v z ∨ base3 (u ^^^ z) v w ∨
    base3 (v ^^^ w) u z ∨ base3 (v ^^^ z) u w ∨ base3 (w ^^^ z) u v := by
  unfold rich evenLabel at no
  unfold dot at *
  simp only [base3,Twelve.diag,Nib,V] at *
  bv_decide (config := {timeout:=90})

end MC.Cut.Strip.Right
