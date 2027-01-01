import ArchPrices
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

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
def oddRecipe (t : Nat) (u f : Nib) (L : List Nib) :=
  assemble t atoms4 (u :: (L ++ atoms4).map (project4 u f)) (L.length + 3)

def oddMenu (t : Nat) (u : Nib) (L : List Nib) : Prop :=
    let K := L.map (Replay.spread t)
    K.Nodup ∧ (K.all (fun x => !((0:Mask)::inputs).contains x)) ∧
    let f : Nib := 15
    dot f u ∧
      let G := oddRecipe t u f L
      let S := G.map val ++ (0:Mask)::inputs
      readyList (0::inputs) G ∧ S.contains (Replay.spread t u) ∧
        (K ++ inputs).all (fun x => S.contains (project t (Replay.spread t u) f x)) ∧
        G.length ≤ K.length + 3

instance (t : Nat) (u : Nib) (L : List Nib) : Decidable (oddMenu t u L) := by
  unfold oddMenu
  infer_instance

theorem oddRecipes : ∀ t ∈ positions, ∀ u : Nib, dot 15 u →
    ∀ L ∈ menus u, oddMenu t u L := by native_decide

def price (t : Nat) (u : Nib) := if t = 7 then (if dot 15 u then 7 else 11) else 5

theorem fiveLast : ∀ f : Nib, globalCost false f = 5 → globalCost true f = 11 := by native_decide
theorem priceUpper (t : Nat) (u : Nib) : price t u ≤ 11 := by unfold price;split <;> first | decide | split <;> decide
end Bridge

end
end MC.Cut.Strip.Fold
