import SpanTwin
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
/-- A short list of proposed coefficients. Each candidate packs four nibbles.
The proof checks the complete gate schedule produced from any accepted choice. -/
def options (x y : Nib) : List Nat :=
  match x.toNat, y.toNat with
  | 1,2 => [0xe5e1, 0xed21]
  | 1,3 => [0x2323]
  | 1,4 => [0xe3e1, 0xe9e1]
  | 1,5 => [0x4747]
  | 1,6 => [0xa72f, 0x414f]
  | 1,7 => [0xcbc3, 0x434b]
  | 1,8 => [0xe3e1, 0xe781]
  | 1,9 => [0x8989]
  | 1,10 => [0x6b2f, 0x6161]
  | 1,11 => [0xc7c3, 0x6d67]
  | 1,12 => [0x6d4f, 0x6161]
  | 1,13 => [0xa787, 0x4949]
  | 1,14 => [0xe7e1, 0xed21]
  | 1,15 => [0xe32f]
  | 2,3 => [0x1313]
  | 2,4 => [0xd3d2, 0xdb42]
  | 2,5 => [0x971f, 0x4242]
  | 2,6 => [0x4646]
  | 2,7 => [0xcbc3, 0x1616]
  | 2,8 => [0xd3d2, 0xd6d2]
  | 2,9 => [0x5b1f, 0x528f]
  | 2,10 => [0x8b8b]
  | 2,11 => [0xc7c3, 0x8387]
  | 2,12 => [0x5e4f, 0x528f]
  | 2,13 => [0xd7d2, 0xde12]
  | 2,14 => [0x9796, 0x8687]
  | 2,15 => [0xd31f]
  | 3,4 => [0x79f1, 0x4242]
  | 3,5 => [0x3d32, 0xb242, 0xba32, 0x3232, 0x132, 0x1032]
  | 3,6 => [0x3e31, 0xb646, 0x3131, 0x131, 0x2031]
  | 3,7 => [0x4646]
  | 3,8 => [0xb5f1, 0xc1f2]
  | 3,9 => [0x3d32, 0x7979, 0x3232, 0x232, 0x1032]
  | 3,10 => [0x3e31, 0x7171, 0x7531, 0x3131, 0x231, 0x2031]
  | 3,11 => [0x8989]
  | 3,12 => [0x7e81, 0xbd42, 0x7171, 0x181, 0x6071, 0x7071]
  | 3,13 => [0x3ef2]
  | 3,14 => [0x3df1]
  | 3,15 => [0xb646, 0x7979, 0x4546, 0x246]
  | 4,5 => [0x1717]
  | 4,6 => [0x2626]
  | 4,7 => [0x9e96, 0x152d]
  | 4,8 => [0xb5b4, 0xb784]
  | 4,9 => [0x3d1f, 0x3434]
  | 4,10 => [0x3e2f, 0x3434]
  | 4,11 => [0xb7b4, 0xbd24]
  | 4,12 => [0x8c8c]
  | 4,13 => [0xa787, 0x1c1c]
  | 4,14 => [0x9796, 0x3d37]
  | 4,15 => [0xb51f]
  | 5,6 => [0xd626, 0x2e21, 0xae21, 0x2121, 0x121, 0x2021, 0x3021]
  | 5,7 => [0x2323]
  | 5,8 => [0xd3f1, 0x8383]
  | 5,9 => [0x7979, 0x8b84, 0x7b84, 0x7474, 0x184, 0x3074]
  | 5,10 => [0xde21, 0x7b84, 0x7171, 0x2424]
  | 5,11 => [0x5ef4]
  | 5,12 => [0x7c7c, 0x8e81, 0x7e81, 0x7171, 0x181, 0x6071]
  | 5,13 => [0x8989]
  | 5,14 => [0x5bf1]
  | 5,15 => [0xd323, 0x7979]
  | 6,7 => [0x1313]
  | 6,8 => [0xe3f2, 0x8383]
  | 6,9 => [0xed12, 0x7b84, 0x1212, 0x212, 0x1012]
  | 6,10 => [0x6b64, 0x7474, 0x7564, 0x6464, 0x264, 0x2064]
  | 6,11 => [0x6df4]
  | 6,12 => [0x6d62, 0x7c7c, 0x6262, 0x262, 0x4062]
  | 6,13 => [0x6bf2]
  | 6,14 => [0x8b8b]
  | 6,15 => [0xe313, 0x7c7c, 0x1313, 0x213]
  | 7,8 => [0xb787, 0xe781]
  | 7,9 => [0xe98f]
  | 7,10 => [0xda8f]
  | 7,11 => [0xb7b4, 0x8487]
  | 7,12 => [0xbc8f]
  | 7,13 => [0xd7d2, 0x8287]
  | 7,14 => [0xe7e1, 0x8187]
  | 7,15 => [0x8989]
  | 8,9 => [0x1919]
  | 8,10 => [0x2b2b]
  | 8,11 => [0x6d69, 0x292d]
  | 8,12 => [0x4c4c]
  | 8,13 => [0x6b69, 0x3e3b]
  | 8,14 => [0x5b4b, 0x2c2c]
  | 8,15 => [0x791f]
  | 9,10 => [0x9e91, 0xd121, 0xd521, 0x2121, 0x121, 0x321, 0x2021]
  | 9,11 => [0x2323]
  | 9,12 => [0x9e91, 0xbc4c, 0x6161, 0x191, 0x6061]
  | 9,13 => [0x4747]
  | 9,14 => [0x97f1]
  | 9,15 => [0xd323, 0xbc4c, 0x2323, 0x123]
  | 10,11 => [0x1313]
  | 10,12 => [0xbc4c, 0x4d42, 0x5d42, 0x4242, 0x242, 0x4042, 0x5042]
  | 10,13 => [0xa7f2]
  | 10,14 => [0x4646]
  | 10,15 => [0xe313, 0xb646]
  | 11,12 => [0x7c4f]
  | 11,13 => [0xdbd2, 0x424b]
  | 11,14 => [0xebe1, 0x9196]
  | 11,15 => [0x4646]
  | 12,13 => [0x1717]
  | 12,14 => [0x2626]
  | 12,15 => [0xd626, 0xe919, 0x1616, 0x716]
  | 13,14 => [0xede1, 0x9196]
  | 13,15 => [0x2323]
  | 14,15 => [0x1313]
  | _,_ => []

def mid (X Y : Mask) (c : Nat) :=
  double 7 7 X Y (BitVec.ofNat 4 c) (BitVec.ofNat 4 (c/16))

def tailMap (X Y : Mask) (c : Nat) := mid X Y (c/256)

def stock7 (D : BitVec 16) := (keys.filter (member D)).map (Replay.spread 7)

def schedule (D : BitVec 16) (x y : Nib) (c : Nat) :=
  let L := keys.filter (member D)
  let projectOne := fun (n : Nat) (v : Nib) =>
    v ^^^ (if dot (BitVec.ofNat 4 n) v then x else 0) ^^^
      (if dot (BitVec.ofNat 4 (n/16)) v then y else 0)
  assemble 7 L ((x ^^^ y) :: (L.map (projectOne c) ++ L.map (projectOne (c/256)))) 6

def priceCheck (D : BitVec 16) (x y z : Nib) (c n : Nat) : Prop :=
  let X := Replay.spread 7 x
  let Y := Replay.spread 7 y
  let A := mid X Y c
  let B := tailMap X Y c
  let I := stock7 D
  let G := schedule D x y c
  let K := G.map val ++ I
  A X = 0 ∧ A Y = 0 ∧
    (if z = 0 then B X = 0 ∧ B Y = 0 else B (Replay.spread 7 z) = 0) ∧
    G.length + damages A 3 + damages A 4 + damages B 7 ≤ n ∧
    readyList I G ∧ K.contains (X ^^^ Y) ∧
    I.all (fun v => K.contains (A v) && K.contains (B v)) = true

instance (D : BitVec 16) (x y z : Nib) (c n : Nat) : Decidable (priceCheck D x y z c n) := by
  unfold priceCheck;dsimp only;infer_instance

def residueCase (D : BitVec 16) (x y z : Nib) :=
  y = 15 ∧ z = 15 ∧
    ((x = 3 ∧ D = 34111) ∨ (x = 6 ∧ D = 34167) ∨
      (x = 9 ∧ D = 34615) ∨ (x = 12 ∧ D = 38199))

instance (D : BitVec 16) (x y z : Nib) : Decidable (residueCase D x y z) := by
  unfold residueCase;infer_instance

def offer (D : BitVec 16) (x y : Nib) :=
  (∃ c ∈ options x y, priceCheck D x y 0 c 11) ∨
  ((∃ c ∈ options x y, priceCheck D x y 0 c 12) ∧
    ∀ z ∈ [x,y,x ^^^ y], member D z →
      (residueCase D x y z ∨ ∃ c ∈ options x y, priceCheck D x y z c 11))

instance (D : BitVec 16) (x y : Nib) : Decidable (offer D x y) := by
  unfold offer;infer_instance

theorem certificate : ∀ D : BitVec 16, atoms4.all (member D) → complete D →
    ∀ x : Nib, member D x → x ≠ 0 → ∀ y : Nib, member D y → x.toNat < y.toNat → offer D x y := by
  native_decide
end SpanX

end
end MC.Cut.Strip.Fold
