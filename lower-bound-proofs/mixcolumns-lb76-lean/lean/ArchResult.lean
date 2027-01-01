import ArchEdge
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
theorem through93 (p : Valid F) (l : F.length ≤ 79) (v : routedCost F ≤ 93) :
    routedCost F = 93 ∧ (affected F).length = 2 ∧
      ((F.length = 79 ∧ ¬Rich F ∧ SplitCase F ∧ (branchBlocks F).length = 0) ∨
        (Rich F ∧ (branchBlocks F).length = 1 ∧ ∃ r s, At93 F r s)) := by
  have a := minimumTwo p l
  have b := Trail.pressure p
  have z := short79 p l
  have u : (affected F).length = 2 := by omega
  refine ⟨by omega,u,?_⟩
  by_cases h : Rich F
  · obtain ⟨_,_,f,y⟩ := rich93 p l h v
    exact .inr ⟨h,f,y⟩
  have e : (branchBlocks F).length = 0 := by
    apply Classical.byContradiction;intro w
    exact h (richOf p (by omega))
  have g : F.length = 79 := by
    apply Classical.byContradiction;intro w
    have := branch79 p (by omega) u;omega
  refine .inl ⟨g,h,⟨u,fun r d => straightOf p r ?_⟩,e⟩
  intro k
  have m : r ∈ branchBlocks F := List.mem_filter.mpr ⟨d,decide_eq_true k⟩
  have := List.length_pos_of_mem m;omega

/-- All conclusions concern the very same fresh witness. -/
structure Obstruction (F : List Gate) : Prop where
  old : Relay.Obstruction F
  imports : ∃ X, Foreign F X
  line : ∀ t T, Global F t T → 80 ≤ F.length ∧
    88 + (chargedArms F T).length ≤ F.length + price t (nib t T)
  plane : ∀ t w X Y, t ∈ positions → w ∈ positions → localTo t X → localTo w Y →
    X ∈ stage F → Y ∈ stage F → X ≠ 0 → Y ≠ 0 → t ≠ w → InPlane F X Y →
    88 + (F.filter (zeroGate F X Y)).length ≤ F.length + price t (nib t X) + price w (nib w Y)
  same : ∀ t X Y, t ∈ positions → localTo t X → localTo t Y →
    X ∈ stage F → Y ∈ stage F → X ≠ 0 → Y ≠ 0 → X ≠ Y → InPlane F X Y →
    88 + (F.filter (zeroGate F X Y)).length ≤ F.length + samePrice t (nib t X) (nib t Y)
  floor : routedCost F ≤ 92 → 80 ≤ F.length
  small : F.length ≤ 79 → 93 ≤ routedCost F ∧ 14 + Routes.absent F ≤ repeats F ∧
    (Independent3 F ∨ PairCase F)
  side : F.length ≤ 79 → routedCost F ≤ 93 →
    routedCost F = 93 ∧ (affected F).length = 2 ∧
      ((F.length = 79 ∧ ¬Rich F ∧ SplitCase F ∧ (branchBlocks F).length = 0) ∨
        (Rich F ∧ (branchBlocks F).length = 1 ∧ ∃ r s, At93 F r s))
  edge : F.length ≤ 78 → routedCost F ≤ 93 →
    routedCost F = 93 ∧ Rich F ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧
    ∃ r s, AtEdge F r s

theorem strengthen (o : Relay.Obstruction F) : Obstruction F := by
  have k := o.old.old.old.base.base.old.old.1.old.old
  have p := k.valid
  exact ⟨o,existsForeign p k.high,fun _ _ q => ⟨line80 q,linePrice q⟩,
    fun _ _ _ _ => planePrice p,fun _ _ _ => sharedPrice p,floor80 p,
    fun l => ⟨(short79 p l).1,(short79 p l).2,ranks p l⟩,through93 p,boundary93 p⟩

theorem reduction88 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction F := by
  obtain ⟨F,w,y⟩ := Relay.reduction88 h l
  exact ⟨F,w,strengthen y⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Obstruction F := by
  rw [Relay.optimalIff88]
  constructor
  · rintro h ⟨F,y⟩
    exact h ⟨F,y.old⟩
  rintro h ⟨F,y⟩
  exact h ⟨F,strengthen y⟩
end Bridge

end
end MC.Cut.Strip.Fold
