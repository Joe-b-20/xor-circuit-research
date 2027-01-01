import RelayShape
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

def pairs4 : List Nib := [3,5,6,9,10,12]

/-- Candidate lists of old stage values to replace, expressed in one stripe.
A pair costs one XOR. For a triple or the full mask consider a last XOR
and its non-input parents. A full mask with one unit parent needs one
additional pair, which can be any pair already in that stripe. -/
def menus (u : Nib) : List (List Nib) :=
  if atoms4.contains u then [[]]
  else if pairs4.contains u then [[u]]
  else (keys.filter (fun a => a != 0 && a.toNat < (a ^^^ u).toNat)).flatMap fun a =>
    let b := a ^^^ u
    let L := [u] ++ ([a,b].filter fun x => !atoms4.contains x)
    if u == 15 && L.length == 2 then pairs4.map fun k => k :: L else [L]

def dropNib (D : BitVec 16) (u : Nib) := D &&& ~~~((1 : BitVec 16) <<< u.toNat)

theorem menuTable : ∀ D : BitVec 16, atoms4.all (member D) →
    ∀ u : Nib, member D u → u ≠ 0 →
      (menus u).any (fun L => L.all (member D)) ∨
        closed D (dropNib D u) ∨ closed D 0x117 := by native_decide

def project4 (u f x : Nib) := if dot f x then x ^^^ u else x

/-- Try to synthesize requested values directly. The certificate below
checks actual gate order, inputs, outputs and cost independently of this search. -/
def chooseGate (A B : List Nib) : Option (Nib × Nib) := Id.run do
  for x in B do
    if !A.contains x then
      for y in A do
        if A.contains (x ^^^ y) then return some (y,x ^^^ y)
  return none

def assemble (t : Nat) (A B : List Nib) : Nat → List Gate
  | 0 => []
  | n+1 =>
    match chooseGate A B with
    | none => []
    | some (x,y) =>
      (Replay.spread t x,Replay.spread t y) :: assemble t ((x ^^^ y)::A) B n

def recipe (t : Nat) (u f : Nib) (L : List Nib) :=
  assemble t atoms4 (u :: (L ++ atoms4).map (project4 u f)) L.length

def readyMenu (t : Nat) (u : Nib) (L : List Nib) : Prop :=
    let K := L.map (Replay.spread t)
    K.Nodup ∧ (K.all (fun x => !((0:Mask)::inputs).contains x)) ∧
    ∃ f : Nib, dot f u ∧ globalCost false f = 5 ∧
      let G := recipe t u f L
      let S := G.map val ++ (0:Mask)::inputs
      readyList (0::inputs) G ∧ S.contains (Replay.spread t u) ∧
        (K ++ inputs).all (fun x => S.contains (project t (Replay.spread t u) f x)) ∧
        G.length ≤ K.length

instance (t : Nat) (u : Nib) (L : List Nib) : Decidable (readyMenu t u L) := by
  unfold readyMenu
  infer_instance

theorem recipes : ∀ t ∈ positions, ∀ u : Nib, u ≠ 0 →
    ∀ L ∈ menus u, readyMenu t u L := by native_decide

end
end MC.Cut.Strip.Fold
