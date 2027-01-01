import JointTen
import No037
import RippleDirect
import CompileBlock
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open Seventh

theorem highFour (p : Valid F) : 4 ≤ (F.filter highOnly).length := by
  have cap : (primary (col 7)).all (fun a =>
      decide (Seventh.shape.key a ≠ 0 ∧ Seventh.shape.key a ∉ inputs.map Seventh.shape.key ∧
      Seventh.shape.key a &&& (stripe 0 ||| stripe 3) = 0)) := by native_decide
  have nd : sig7.Nodup := by native_decide
  have inc : sig7 ⊆ (F.filter highOnly).map (fun g => Seventh.shape.key (val g)) := by
    intro a j
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp j
    obtain ⟨c,i,x⟩ := of_decide_eq_true (List.all_eq_true.mp cap _ d)
    exact signature p (p.ok.2 _ (RankEdit.over 7 (by decide) d)) c i x
  have := subLen nd inc
  rw [show sig7.length = 4 by decide,List.length_map] at this
  exact this

theorem joint44 (p : Valid F) :
    44 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have := Seventh.counts F
  have := fourteen p
  have := highFour p
  have := joint26 p
  omega

theorem joint45 (p : Valid F) (h : 1 ≤ Joint.paid F 7) :
    45 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have := Seventh.counts F
  have := fourteen p
  have := fiveHigh p h
  have := joint26 p
  omega

/-- Copy-free subprogram extraction is sufficient to transfer all four
    mask-based filter bounds to arbitrary circuits, even with repeated masks. -/
theorem allPrograms (p : Computes F) :
    10 ≤ (F.filter Triple.helper).length ∧ 26 ≤ (F.filter Triple.live).length ∧
    37 ≤ LastPressure.pressure F ∧ 44 ≤ (F.filter (fun g => !Triple.quiet (val g))).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (p.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨h,c⟩
  have mono (f : Gate → Bool) : (G.filter f).length ≤ (F.filter f).length :=
    (s.filter f).length_le
  refine ⟨Nat.le_trans (jointTen v) (mono _),Nat.le_trans (joint26 v) (mono _),
    Nat.le_trans (joint37 v) ?_,Nat.le_trans (joint44 v) (mono _)⟩
  exact Nat.add_le_add (mono _) (mono _)

theorem special81 (p : Valid F) (h : affected F ⊆ [0,3]) :
    81 + Bundle.Stage.spare (plan F) 1 + Bundle.Stage.spare (plan F) 4 ≤ F.length := by
  have := Triple.chargeSharp p h
  have := joint26 p
  have := Triple.eleven p
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
