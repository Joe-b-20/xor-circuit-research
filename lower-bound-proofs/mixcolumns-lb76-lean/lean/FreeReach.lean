import SimpleCross

namespace MC.Side
inductive ReachWith (H S : List Val) : Val → Prop
| base {x} : x ∈ base → ReachWith H S x
| seed {x} : x ∈ S → ReachWith H S x
| step {x y} : ReachWith H S x → ReachWith H S y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) →
    ReachWith H S (x ^^^ y)
end MC.Side

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open MC.Side (ReachWith)
abbrev P (F : List Gate) (i j : Nat) :=
  (F.filter (pureHelper i j)).map fun g => face i (val g)
abbrev M (F : List Gate) (i j : Nat) :=
  F.filter fun g => Triple.helper g && nib i (val g) != 0 && nib j (val g) != 0
def PairSum (F : List Gate) (i j : Nat) (t : MC.Side.Val) : Prop :=
  (∃ a ∈ M F i j, ∃ b ∈ M F i j, nib j (val a) = nib j (val b) ∧
    nib i (val a) ≠ nib i (val b) ∧ face i (val a) ^^^ face i (val b) = t) ∨
  ∃ g ∈ M F i j, nib i (val g) = t.extractLsb' 0 4
def D (F : List Gate) (i j : Nat) :=
  MC.Side.targets.filter (fun t => decide (PairSum F i j t))

end
end MC.Cut.Strip.Fold.Triad.TwoGap
