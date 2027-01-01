import Weights
namespace MC.Slices
open MC.Distance
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

/- Pack three input words at a fixed bit position into three nibbles.
Inside each nibble, bit i corresponds to byte i of the AES column. -/
def nib (j : Nat) (x : Mask) :=
  let y := x >>> j
  (y &&& 1) ||| ((y >>> 7) &&& 2) ||| ((y >>> 14) &&& 4) ||| ((y >>> 21) &&& 8)
def slice (j : Nat) (a b c : Mask) :=
  nib j a ||| (nib j b <<< 4) ||| (nib j c <<< 8)
def rainbow (a b c : Mask) := a &&& b = b &&& c ∧ b &&& c = a &&& c
def valid (x : Mask) : Bool :=
  x < 4096 && ((x &&& (x >>> 4)) &&& 15) == (((x >>> 4) &&& (x >>> 8)) &&& 15) &&
  (((x >>> 4) &&& (x >>> 8)) &&& 15) == ((x &&& (x >>> 8)) &&& 15)
def states := ((List.range 4096).map (BitVec.ofNat 32)).filter valid
def top : Mask := 0x842
def nextByte (u : Mask) := ((u >>> 1) &&& 0x777) ||| ((u <<< 3) &&& 0x888)
def carry (u : Mask) := u ^^^ nextByte u
def stay (u : Mask) := nextByte u ^^^ nextByte (nextByte u) ^^^ nextByte (nextByte (nextByte u))
def out (j : Nat) (p u : Mask) :=
  stay u ^^^ carry p ^^^ (if (0x1b : Nat).testBit j then carry top else 0)
def support (x : Mask) := (x ||| (x >>> 4) ||| (x >>> 8)) &&& 15
def weight (x : Mask) := wt (support x)

def transition (j : Nat) (u : Mask) (a : Mask × Nat) :=
  let v := out j a.1 u
  if valid v then a.2 + weight u + weight v else 1000

def least (f : Mask × Nat → Nat) (L : List (Mask × Nat)) :=
  L.foldr (fun x y => min (f x) y) 1000

theorem costs {f : Mask × Nat → Nat} {a : Mask × Nat} {L : List (Mask × Nat)}
    (h : a ∈ L) : least f L ≤ f a := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    change min (f x) (least f L) ≤ f a
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.min_le_left _ _
    exact Nat.le_trans (Nat.min_le_right _ _) (ih m)

@[noinline] def step (j : Nat) (prev : List (Mask × Nat)) :=
  states.map fun u => (u,least (transition j u) prev)

def layer : Nat → List (Mask × Nat)
  | 0 => [(0,0)]
  | j+1 => step j (layer j)

/-- A path records the number of slices, last slice and total support. -/
inductive Path : Nat → Mask → Nat → Prop where
  | start : Path 0 0 0
  | more {j n : Nat} {p u : Mask} : Path j p n → u ∈ states → valid (out j p u) = true →
      Path (j+1) u (n + weight u + weight (out j p u))

theorem sound {j n : Nat} {p : Mask} (h : Path j p n) :
    ∃ b, (p,b) ∈ layer j ∧ b ≤ n := by
  induction h with
  | start => exact ⟨0,List.mem_cons_self,Nat.le_refl 0⟩
  | @more j n p u _ m v ih =>
    obtain ⟨b,t,l⟩ := ih
    refine ⟨least (transition j u) (layer j),?_,?_⟩
    · rw [layer,step]
      exact List.mem_map.mpr ⟨u,m,rfl⟩
    have s := costs (f := transition j u) t
    simp only [transition,v,if_true] at s
    exact Nat.le_trans s (Nat.add_le_add_right (Nat.add_le_add_right l _) _)

theorem check : (layer 8).all (fun a => a.1 != top || a.2 == 26) = true := by native_decide
theorem atLeast26 {n : Nat} (h : Path 8 top n) : 26 ≤ n := by
  obtain ⟨b,m,l⟩ := sound h
  have e : b = 26 := by simpa using List.all_eq_true.mp check _ m
  exact e ▸ l

#print axioms MC.Slices.atLeast26
end MC.Slices
