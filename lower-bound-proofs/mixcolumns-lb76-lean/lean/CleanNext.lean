import CleanClose
import SeparateHelpers

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes Physical
open Seventh (incoming)
open TwoHoles Core.Trim
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- The two bounds use the same circuit. At most 33 charged gates
    leaves room for neither the ten- nor the eleven-helper case. -/
theorem live28 (p : Valid F) (cap : (F.filter charged).length ≤ 33) :
    28 ≤ (F.filter Triple.live).length := by
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := split_charge F
  by_cases s : (F.filter Triple.helper).length ≤ 10
  · have := even34 p (fun _ m a => TwoGap.Shear.even p.ok s m a)
    omega
  by_cases t : (F.filter Triple.helper).length ≤ 11
  · have := elevenHigh p t
    omega
  omega

theorem wide32 (p : Valid F)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (n : effective F = 1)
    (cap : (F.filter charged).length ≤ 36) :
    32 ≤ (F.filter Triple.live).length + (F.filter richGate).length + over F := by
  obtain ⟨G,v,a,b⟩ := (wideSavings p num z n).2
  have := live28 v (by omega)
  omega

/-- On the direct-input branch a single effective repeat costs
    either 37 charged gates or 80 minus the total number of repeats. -/
theorem wide80 (p : Valid F) (cl : Clean F [5,6,7])
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (n : effective F = 1)
    (cap : (F.filter charged).length ≤ 36) :
    80 + full F ≤ F.length + over F := by
  have sp : quietAux F := fun _ m => by have := List.length_pos_of_mem m; omega
  have out := quietExitsAux p sp (by omega)
  have := wide32 p num z n cap
  have := fees124 F
  have := twelve124 p (existsExit out)
  have b := arbitraryClean p cl
  change (F.filter Triple.live).length + TwoHoles.fees F + _ + _ + _ ≤ _ at b
  have v : (TwoHoles.bank F).length =
      Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold full
  omega

theorem focused78 (p : Valid F) (cl : Clean F [5,6,7])
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    78 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨i,n,o,z,_⟩ := exactJoint p.ok low
  have := visiblePartition F
  have := (cleanLimits p cl).2.2.1
  have := wide80 p cl (.inl i) z n (by omega)
  omega

structure NextEndpoint (F : List Gate) : Prop where
  len : F.length = 77
  hasRepeat : 1 ≤ effective F
  exit : 0 < (exits2 F).length
  incomingCount : 15 ≤ (F.filter incoming).length
  visibleCost : 50 ≤ visible F + (F.filter aux2).length
  lower : 17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length
  upper : over F + (F.filter incoming).length + (F.filter aux2).length + indicator F ≤ 18
  direct : ((F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12) →
    (F.filter aux2).length = 0 → effective F = 1 →
    over F = 3 ∧ (F.filter incoming).length = 15 ∧ full F = 0 ∧
    (F.filter charged).length = 36 ∧ ¬evenActive F
  even : evenActive F →
    over F + (F.filter incoming).length + (F.filter aux2).length = 17 ∧
    visible F + (F.filter aux2).length = 51 ∧ indicator F = 0 ∧
    (F.filter charged).length = 34 + over F

theorem cleanAt77 (p : Valid F) (cl : Clean F [5,6,7]) (l : F.length ≤ 77) :
    NextEndpoint F := by
  have seven : Clean F [7] := fun i m => cl i ((by decide : [7] ⊆ [5,6,7]) m)
  obtain ⟨cost,_,vis⟩ := cleanSevenPrice p seven
  have := clean567_77 p cl
  have := (cleanLimits p cl).2.2.1
  have := visiblePartition F
  have sum : 17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length := by
    apply Nat.le_of_not_gt
    intro small
    have := focused78 p cl (by omega)
    omega
  have r : 1 ≤ effective F := by
    apply Nat.le_of_not_gt
    intro z
    have no := zeroRepeat77 p l cl (by omega)
    have := no.charge
    have := even34 p no.even
    omega
  obtain ⟨ex,inc,_⟩ := (clean77 p l cl).repeated r
  refine ⟨by omega,r,ex,inc,vis,sum,by omega,?_,?_⟩
  · intro num z n
    have := wide80 p cl num z n (by omega)
    exact ⟨by omega,by omega,by omega,by omega,fun a => by have := even34 p a; omega⟩
  intro a
  have := even34 p a
  exact ⟨by omega,by omega,by omega,by omega⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior
