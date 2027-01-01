import ExitBoundary
import GateExit
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
variable {F : Plan}

theorem skipOne (p : Valid F) (u : totalCost F ≤ 89)
    (a : Joint.paid F.root 1 + Joint.paid F.root 2 +
        (if Joint.paid F.root 4 = 0 then 0 else 1) ≤ 2) :
    Joint.paid F.root 4 ≠ 1 := by
  intro b
  rw [if_neg (by omega)] at a
  have y : gain F 2 ≤ Joint.paid F.root 2 := (charge p (i:=2) (by decide)).1
  have t : gain F 4 ≤ Joint.paid F.root 4 := (charge p (i:=4) (by decide)).1
  obtain ⟨_,_,_,h0,h2,_⟩ := paidBoundary p u (by rw [if_neg (by omega)];exact a)
  have h3 := (midCost p).2.1
  have s := flowSum p
  obtain ⟨_,u5,z⟩ := linkCost p (i:=5) (by decide)
  obtain ⟨_,u6,_⟩ := linkCost p (i:=6) (by decide)
  have h7 := (linkCost p (i:=7) (by decide)).1
  rw [show prev 5 = 4 by decide] at u5 z
  rw [show prev 6 = 5 by decide] at u6
  have m := (gainBound p (i:=5) (by decide)).2.1
  have v := z ((gainBound p (i:=5) (by decide)).2.2.1.mp (by omega))
  have e : cost (W F 4) ≤ Joint.paid F.root 4 := entryPrice p.fr (i:=4) (by decide)
  obtain ⟨q,_,_,_,r,_⟩ := stagePoints F 4
  have := r (by omega)
  omega
end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}

/-- No bound on routed cost is needed. If the paid stripes exhaust the
    two available places, every nonquiet gate preserves stripe five and
    parity on stripe six, including gates returning to quiet values. -/
theorem tightAny (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (h : 2 ≤ Joint.paid F 1 + Joint.paid F 2 + (if Joint.paid F 4 = 0 then 0 else 1)) :
    (spare F).length = 0 ∧ fees F = 12 ∧ (F.filter Triple.helper).length = 10 ∧
    (F.filter Triple.terminal).length = 16 ∧
    primary (col 2) ⊆ (exits2 F).map val ∧
    (F.filter Seventh.incoming).length = 15 ∧ (F.filter Seventh.highOnly).length = 7 ∧
    (F.filter fun g => !Triple.quiet (val g)).length = 48 ∧
    (∀ g ∈ F, ¬Triple.quiet g.1 ∨ ¬Triple.quiet g.2 →
      val g &&& stripe 5 = 0 ∧ TwoGap.Shear.parity (nib 6 (val g)) = false) := by
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have w := visibleClean p (cleanOf F (by decide : [5,6] ⊆ positions) s (by decide))
  obtain ⟨b,cap,_⟩ := rankRise p c l
  have u := arbitraryClean p c
  have a : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + (spare F).length := by
    unfold bank Joint.paid
    simp only [List.length_map,List.length_append]
  have z : (spare F).length = 0 := by omega
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := TwoGap.jointTen p
  unfold LastPressure.pressure at u
  unfold fees at b ⊢
  have ten : (F.filter Triple.helper).length = 10 := by omega
  have i := (fifteen76 p c l).1
  have := Seventh.counts F
  have := TwoGap.Shear.seven p (by omega)
  have inc : (F.filter Seventh.incoming).length = 15 := by omega
  refine ⟨z,by omega,ten,by omega,fourExits p c z (by omega),inc,by omega,by omega,?_⟩
  intro g m v
  have ex := (exitPressure76 p l c).1
  obtain ⟨j,k⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have t := Exterior.constrained p.ok (columnTwoRank p k (by simp)) (by omega) (Exterior.touch p.ok m v)
  unfold Exterior.tag stripe at t
  unfold stripe TwoGap.Shear.parity nib
  unfold Mask at *
  bv_decide

theorem routesAt96 (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96) :
    (Joint.paid F 4 = 0 ∧ Joint.paid F 1 = 1 ∧ Joint.paid F 2 = 1 ∧ Routes.size F 2 = 13 ∨
     2 ≤ Joint.paid F 4 ∧ Joint.paid F 1 + Joint.paid F 2 = 1 ∧ Routes.size F 2 = 14) ∧
    3 ≤ Joint.paid F 7 := by
  obtain ⟨_,_,_,P,e,v,t,w⟩ := onlyTwo96 p l s r
  obtain ⟨_,m,cap⟩ := anyRouting76 p l s
  obtain ⟨eq,x,y,_,k,f⟩ := Bundle.Stage.paidBoundary v (by omega) (by rw [e];omega)
  have a := Bundle.Stage.skipOne v (by omega) (by rw [e];omega)
  have d := (Bundle.Stage.charge v (i:=7) (by decide)).2.1 f
  have q := w 2 (by decide)
  obtain ⟨j,u⟩ := List.mem_filter.mp m
  have b : guaranteed F 2 = 3 := by
    rw [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp j).2),if_pos (of_decide_eq_true u)]
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh,b] at q
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at k
  rw [e] at eq x y d a
  split at eq <;> omega
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
