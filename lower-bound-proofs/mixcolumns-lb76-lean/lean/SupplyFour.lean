import SupplyOdd
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000

def xor4 (a b c d : Nib) (u v w z : Mask) (i : Nat) :=
  (if a.getLsbD i then u else 0) ^^^ (if b.getLsbD i then v else 0) ^^^
  (if c.getLsbD i then w else 0) ^^^ (if d.getLsbD i then z else 0)
def lines (a b c d : Nib) (u v w z : Mask) :=
  (xor4 a b c d u v w z 0 &&& 0x8c8c8c8c) = 0x8888 ∧
  (xor4 a b c d u v w z 1 &&& 0x8c8c8c8c) = 0x888800 ∧
  (xor4 a b c d u v w z 2 &&& 0x8c8c8c8c) = 0x88880000 ∧
  (xor4 a b c d u v w z 3 &&& 0x8c8c8c8c) = 0x88000088
def direct (u v w z : Mask) := basis u v w ∨ basis u v z ∨ basis u w z ∨ basis v w z
def extraGate (u v w z : Mask) :=
    basis (u ^^^ v) w z ∨ basis (u ^^^ w) v z ∨ basis (u ^^^ z) v w ∨
    basis (v ^^^ w) u z ∨ basis (v ^^^ z) u w ∨ basis (w ^^^ z) u v

theorem lift4 (a b c d : Nib) (u v w z : Mask) (m : lines a b c d u v w z)
    (no : ¬rich a b c d) : direct u v w z ∨ extraGate u v w z := by
  simp only [lines,xor4,rich,evenLabel,direct,extraGate,basis,valid,point,nib,even,Joint.image,
    stripe,Twelve.pack,base3,Twelve.diag,V,Nib] at *
  bv_decide (config := {timeout:=150})

theorem lift3 (a b c d : Nib) (u v w z : Mask) (m : lines a b c d u v w z)
    (short : d = 0 ∨ (valid u ∧ valid v ∧ valid w ∧ valid z ∧
        (Twelve.diag (point u) ∨ point u = 0) ∧ (Twelve.diag (point v) ∨ point v = 0) ∧
        (Twelve.diag (point w) ∨ point w = 0) ∧ (Twelve.diag (point z) ∨ point z = 0))) :
    direct u v w z := by
  simp only [lines,xor4,direct,basis,valid,point,nib,even,Joint.image,stripe,Twelve.pack,base3,Twelve.diag,V] at *
  bv_decide (config := {timeout:=150})
end MC.Cut.Strip.Supply
