import PaletteBase
namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def init : List Nib := [1,1,2,2,4,4,8,8]
def cheap : List Nib := [0,1,2,4,8]
def need : List Nib := [9,3,6,12,14,13,11,7]
def uniq : List Nib → List Nib
  | [] => []
  | a::T => if T.contains a then uniq T else a::uniq T

def valid (U : List Nib) : Bool :=
  let D := uniq U
  decide (D.length ≤ 10) &&
  D.all (fun r => !need.all (fun i => D.contains i || D.contains (i ^^^ r)) ||
     ((r == 5 || r == 10 || r == 15) && (D.all (fun x =>
       !(x == 5 || x == 10 || x == 15) || x == r))))

/-- Equal current signatures are interchangeable. Take one occurrence of
each chosen name, visiting unordered pairs. The active multiset drops zero
tokens but the palette remembers each merge value, including zero. -/
def check : Nat → List Nib → List Nib → Bool
  | 0, _, U => valid U
  | n+1,T,U => valid U &&
      (uniq T).all (fun a =>
        let L := T.erase a
        (uniq L).all (fun b =>
          if a.toNat ≤ b.toNat then
            let c := a ^^^ b
            let M := L.erase b
            check n (if c = 0 then M else c::M) (c::U)
          else true))

theorem verified : check 8 init cheap := by native_decide
end MC.Cut.Strip.Fold.Triad.Exterior.Palette
