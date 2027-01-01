import TimedPrice
import HeavyRigidity
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open Physical

private def selectedBlocks (a b c d e f : Bool) : List Nat :=
  (if a then [0] else []) ++ (if b then [2] else []) ++ (if c then [3] else []) ++
  (if d then [5] else []) ++ (if e then [6] else []) ++ (if f then [7] else [])

private def trios (A : List Nat) : Prop :=
  (0 ∈ A ∨ 3 ∈ A ∨ A ⊆ [2,5,6,7]) ∧
  (A.length = 3 → [0,3] ⊆ A → A = [0,2,3] ∨ A ⊆ [0,3,5] ∨ A ⊆ [0,3,6] ∨ A ⊆ [0,3,7])
private instance (A : List Nat) : Decidable (trios A) := by unfold trios;infer_instance

private theorem classify (F : List Gate) : trios (affected F) := by
  have tab : ∀ a b c d e f : Bool, trios (selectedBlocks a b c d e f) := by native_decide
  let P := fun r => decide (crosses F r)
  change trios (blocks.filter P)
  have rule (L R : List Nat) (i : Nat) :
      (i::L).filter P ++ R = (if P i then [i] else []) ++ (L.filter P ++ R) := by
    rw [List.filter_cons];split <;> simp
  have step (i : Nat) (L : List Nat) :
      (i::L).filter P = (if P i then [i] else []) ++ L.filter P := by
    simpa using rule L [] i
  unfold blocks
  simp only [step,List.filter_nil,List.append_nil]
  simpa only [selectedBlocks,List.append_assoc] using tab (P 0) (P 2) (P 3) (P 5) (P 6) (P 7)

theorem threeWithBoth (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3)
    (b : [0,3] ⊆ affected F) : affected F = [0,2,3] :=
  ((classify F).2 n b).resolve_right (fun s => by have := TwoGap.excludeThreeTails p s;omega)

theorem noThreeSaturated (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3) :
    ¬ Saturated F := by
  intro h
  have s := threeWithBoth p (by omega) n (narrowPaid76 p l n h).2
  obtain ⟨Q,e,v,u,_⟩ := h.1
  have := Exterior.bundle90 p l (by rw [s];decide) Q e v
  omega

/-- At the first possible routed cost there are only two possibilities:
two types of three-block extremality are excluded. -/
theorem routeFork (ok : Computes F) (l : F.length ≤ 76) (r : routedCost F = 96) :
    ((affected F).length = 3 ∧ (branchBlocks F).length ≤ 1 ∧ ¬Saturated F ∧
      ((0 ∈ affected F ∧ 3 ∉ affected F) ∨ (0 ∉ affected F ∧ 3 ∈ affected F))) ∨
    ((affected F).length = 4 ∧ (branchBlocks F).length = 0 ∧ Saturated F) := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have h := Trail.pressure p
  have a := spread77 p (by omega)
  by_cases t : (affected F).length = 3
  · have u := noThreeSaturated p l t
    have s : (branchBlocks F).length ≤ 1 := by
      apply Nat.le_of_not_gt;intro z
      exact u (equalityCase p (by omega))
    have some := (classify F).1
    have hit : 0 ∈ affected F ∨ 3 ∈ affected F := by
      rcases some with v|v|v
      · exact .inl v
      · exact .inr v
      have := ordinary79 p v;omega
    have gap : ¬(0 ∈ affected F ∧ 3 ∈ affected F) := by
      rintro ⟨i,j⟩
      have b : [0,3] ⊆ affected F := by
        intro x m
        simp at m;rcases m with rfl|rfl <;> assumption
      have := (Exterior.route97 ok l (threeWithBoth p (by omega) t b)).1
      omega
    exact .inl ⟨t,s,u,hit.elim (fun i => .inl ⟨i,fun j => gap ⟨i,j⟩⟩)
      (fun j => .inr ⟨fun i => gap ⟨i,j⟩,j⟩)⟩
  exact .inr ⟨by omega,by omega,equalityCase p (by omega)⟩
end
end MC.Cut.Strip.Fold.Triad.Core
