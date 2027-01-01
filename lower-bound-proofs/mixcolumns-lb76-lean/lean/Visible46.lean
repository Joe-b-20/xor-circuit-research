import PureSignals
import LowScore
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
open MC.Bipolar (distinctKeys)

theorem highTradeoff (p : Valid F) (d : (F.filter highOnly).length ≤ 4) :
    12 ≤ (F.filter Triple.helper).length := by
  apply Nat.le_of_not_gt
  intro e
  have n : (F.filter Triple.helper).length ≤ 11 := by omega
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  let U := distinctKeys bothLow (M F 0 3)
  have left (g : Gate) (m : g ∈ M F 0 3) : bothLow g ∈ U := MC.Bipolar.mem bothLow m
  have right (g : Gate) (m : g ∈ M F 3 0) : bothLow g ∈ U := by
    apply left
    simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
    exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
  have a := (stableDimension p d n s).1
  have b := (stableDimension p d n t).1
  have h := size F s
  have l := ownLow p s (distinctKeys Prod.fst U)
    (fun g m => nibIncl (MC.Bipolar.mem Prod.fst (left g m)))
  have r := ownLow p t (distinctKeys Prod.snd U)
    (fun g m => nibIncl (MC.Bipolar.mem Prod.snd (right g m)))
  have f := lowScore p s U Prod.fst Prod.snd (fun g m => ⟨_,left g m,rfl,rfl⟩)
  have g := lowScore p t U Prod.snd Prod.fst (fun g m => ⟨_,right g m,rfl,rfl⟩)
  exact shearImpossible _ _ _ _ _ _ a b (Nat.le_trans (Nat.le_of_eq h) n)
    (MC.Bipolar.length bothLow _) (MC.Bipolar.length Prod.fst U)
    (MC.Bipolar.length Prod.snd U) l r f g (combinedCap p d n)

theorem visible46Valid (p : Valid F) : 46 ≤ Exterior.visible F := by
  apply Nat.le_of_not_gt
  intro e
  obtain ⟨n,_,d,_⟩ := Exterior.atFloor p (by omega)
  have := highTradeoff p (by omega)
  omega

theorem visible46 (ok : Computes F) : 46 ≤ Exterior.visible F := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,a,b,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  exact Nat.le_trans (visible46Valid (F:=G) ⟨a,b⟩) (s.filter _).length_le

#print axioms visible46
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
