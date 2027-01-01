import ThreeProfiles
import AdjustFan
import ThreeAux
import InputDichotomy

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
open TwoHoles (aux2)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

theorem profiles76 (ok : Computes F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    CleanEndpoint F :=
  threeProfiles (MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩) l cl

theorem profiles023 (ok : Computes F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) :
    CleanEndpoint F := by
  have sub : affected F ⊆ [0,2,3] := by rw [s];decide
  exact profiles76 ok l (cleanOf F (by decide : [5,6,7] ⊆ positions) sub (by decide))

/-- Exclusion criterion on the original supplied gate list. -/
theorem physical77 (ok : Computes F) (cl : Clean F [5,6,7])
    (excluded : Joint.paid F 4 ≠ 0 ∨ Exterior.visible F + (F.filter aux2).length ≠ 50 ∨
      over F + (F.filter Seventh.incoming).length + (F.filter aux2).length ≠ 17 ∨
      ¬ remaining76 F) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt; intro l
  have w := profiles76 ok (by omega) cl
  exact excluded.elim (fun h => h w.paid4) (fun u => u.elim (fun h => h w.exactTotal)
    (fun t => t.elim (fun h => h w.exactInputs) (fun h => h w.cases)))

theorem sevenAt76 (ok : Computes F) (l : F.length ≤ 76) (cl : Clean F [7]) :
    33 + over F ≤ (F.filter charged).length ∧ 47 + over F ≤ Exterior.visible F ∧
    50 ≤ Exterior.visible F + (F.filter aux2).length :=
  cleanSevenPrice (MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩) cl

/-- The parity restriction passes to a fresh implementation by wire inclusion. -/
theorem submittedEven (ok : Computes F) (ev : evenActive F) :
    50 ≤ Exterior.visible F + (F.filter aux2).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have sub : wires G ⊆ wires F :=
    (List.Sublist.append (s.map val) (List.Sublist.refl _)).subset
  have a : Exterior.visible G ≤ Exterior.visible F := (s.filter _).length_le
  exact Nat.le_trans (even50 (F:=G) ⟨h,c⟩ (fun _ m => ev _ (sub m)))
    (Nat.add_le_add a (s.filter aux2).length_le)

/-- No minimality, depth, cancellation or distinctness condition on F. -/
theorem unrestrictedProjection (ok : Computes F) :
    76 ≤ F.length ∧ 32 + over F ≤ (F.filter charged).length ∧
    46 + over F ≤ Exterior.visible F ∧
    49 ≤ Exterior.visible F + (F.filter aux2).length ∧
    (evenActive F → 50 ≤ Exterior.visible F + (F.filter aux2).length) ∧
    (F.length ≤ 76 → Clean F [5,6,7] → CleanEndpoint F) := by
  have := overCost32 ok
  have := (overPrice46 ok).1
  exact ⟨MC.unrestricted76 ok,by omega,by omega,joint49 ok,submittedEven ok,profiles76 ok⟩

structure ShiftObstruction (F : List Gate) : Prop extends CrossingObstruction F where
  shift_floor : 32 + over F ≤ (F.filter charged).length
  shift_price : 46 + over F + Exterior.cost (Exterior.captured F Exterior.localRows).length ≤ Exterior.visible F
  shift_joint : 49 ≤ Exterior.visible F + (F.filter aux2).length
  shift_parity : evenActive F → 50 ≤ Exterior.visible F + (F.filter aux2).length
  shift_route7 : Clean F [7] → 33 + over F ≤ (F.filter charged).length ∧
    47 + over F ≤ Exterior.visible F ∧ 50 ≤ Exterior.visible F + (F.filter aux2).length
  shift_boundary : F.length ≤ 76 → Clean F [5,6,7] → CleanEndpoint F
  shift_next : F.length ≤ 77 → Clean F [5,6,7] → Clean77Counts F
  shift_focusCost : over F + (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16 →
    35 ≤ (F.filter charged).length ∧ (evenActive F → 36 ≤ (F.filter charged).length)
  shift_oneRepeat : ((F.filter Seventh.incoming).length = 15 ∨ (F.filter allExt).length = 12) →
    (F.filter aux2).length = 0 → effective F = 1 →
    (∃ K, Concentrated F K) ∧ 35 ≤ (F.filter charged).length ∧
      (evenActive F → 36 ≤ (F.filter charged).length)

theorem shiftCertificate (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ ShiftObstruction F := by
  obtain ⟨F,k,o⟩ := crossingCertificate h l
  have p := o.selected.valid
  obtain ⟨_,a,_,b,c,d⟩ := unrestrictedProjection p.ok
  have := (overPrice46 p.ok).1
  refine ⟨F,k,o,a,by omega,b,c,cleanSevenPrice p,d,clean77 p,focused35 p,?_⟩
  intro u v w
  exact ⟨(wideSavings p u v w).1,(widePrice p u v w).1,wideEven p u v w⟩

/-- Ruling out every such program remains open. -/
theorem optimalIffNoShift : MC.Optimal88 ↔ ¬∃ F, ShiftObstruction F := by
  constructor
  · rintro h ⟨F,p⟩
    exact optimalIffNoCrossing.mp h ⟨F,p.toCrossingObstruction⟩
  intro none
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro l
  obtain ⟨F,_,p⟩ := shiftCertificate h (by omega)
  exact none ⟨F,p⟩

#print axioms unrestrictedProjection
#print axioms optimalIffNoShift
end
end MC.Cut.Strip.Fold.Triad.Core
