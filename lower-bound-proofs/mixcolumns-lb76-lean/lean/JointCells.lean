import AxisNeeds
import ConflictBudget
import Chrono
import RowScores
import PriceArithmetic

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
open MC.Bipolar (distinctKeys)
open MC.Side.PureCount (Need toll OddRoom)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

private theorem swapKeys {α β γ : Type} [DecidableEq γ] (f : β → γ) (g : α → β) (U : List α) :
    distinctKeys f (U.map g) = distinctKeys (fun x => f (g x)) U := by
  induction U with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,MC.Bipolar.distinctKeys,MC.Bipolar.distinctKeys,ih]

/-- The same mixed cells are shared by both orientations. The sum of
    their odd-difference capacities is too small to realize all eight offsets. -/
theorem noCompact33 (p : Valid F)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) : False := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  let U := distinctKeys (fun g => (nib 0 (val g),nib 3 (val g))) (M F 0 3)
  have cells (a b : Nib) : (a,b) ∈ U ↔
      ∃ g ∈ M F 0 3, nib 0 (val g) = a ∧ nib 3 (val g) = b := by
    simp only [U,MC.Bipolar.spec,Prod.mk.injEq]
  have rev (a b : Nib) : (a,b) ∈ U.map Prod.swap ↔
      ∃ g ∈ M F 3 0, nib 3 (val g) = a ∧ nib 0 (val g) = b := by
    rw [swapMixed F 3 0]
    constructor
    · intro m
      obtain ⟨⟨x,y⟩,v,e⟩ := List.mem_map.mp m
      change (y,x) = (a,b) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨g,r,b,c⟩ := (cells _ _).mp v
      exact ⟨_,r,c,b⟩
    rintro ⟨g,m,r,k⟩
    exact List.mem_map.mpr ⟨(b,a),(cells b a).mpr ⟨g,m,k,r⟩,rfl⟩
  have a : (P F 0 3).length ≤ 4 := by
    rw [compactOwn p s fixed]
    exact Shear.fourPure p s c d l h fixed
  have b : (P F 3 0).length ≤ 4 := by
    rw [compactOwn p t fixed]
    exact Shear.fourPure p t c d l h fixed
  have cost := size F s
  rw [←compactOwn p s fixed,←compactOwn p t fixed,h] at cost
  have ub : U.length ≤ (M F 0 3).length := MC.Bipolar.length ..
  have x := axisNeeds p s (by omega) U cells
  have y := axisNeeds p t (by rw [swapMixed F 3 0];omega) _ rev
  rw [swapKeys,swapKeys,List.length_map (f := Prod.swap)] at y
  apply MC.Side.PureCount.incompatible _ _ _ _ _ a b (by omega : U.length ≤ 13) x y
  have z := conflictBudget p s c d l h fixed a b
  unfold OddRoom
  rw [show 13 - (P F 0 3).length - (P F 3 0).length = (M F 0 3).length by omega]
  exact z

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
