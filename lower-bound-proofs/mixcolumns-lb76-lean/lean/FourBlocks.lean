import ThreeFinish
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}
private def selectedBlocks (a b c d e f : Bool) : List Nat :=
  (if a then [0] else []) ++ (if b then [2] else []) ++ (if c then [3] else []) ++
  (if d then [5] else []) ++ (if e then [6] else []) ++ (if f then [7] else [])

private def trios (A : List Nat) : Prop :=
  A.length = 3 → (0 ∈ A ∨ 3 ∈ A) → ¬ [0,3] ⊆ A →
  (¬A ⊆ [2,3,6] ∧ ¬A ⊆ [0,2,5] ∧ ¬A ⊆ [0,2,6]) →
  ¬A ⊆ [2,3,7] → ¬A ⊆ [3,5,7] → ¬A ⊆ [2,3,5] → ¬A ⊆ [0,5,6] →
  A = [0,2,7] ∨ A = [0,5,7] ∨ A = [0,6,7] ∨ A = [3,5,6] ∨ A = [3,6,7]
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

/-- When stripe 2 is clean, the new projected floor forces both 5 and 6. -/
theorem twoOrBoth (p : Valid F) (l : F.length ≤ 78) :
    2 ∈ affected F ∨ (5 ∈ affected F ∧ 6 ∈ affected F) := by
  by_cases a : 2 ∈ affected F
  · exact .inl a
  right
  constructor
  · apply Classical.byContradiction;intro b
    have t : Clean F [2,5] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j m;simp at m;rcases m with rfl|rfl
      · exact a
      exact b)
    have := QuietRoutes.cleanPair79 p (.inl t)
    omega
  apply Classical.byContradiction;intro b
  have t : Clean F [2,6] := cleanOf F (by decide) (List.Subset.refl _) (by
    intro j m;simp at m;rcases m with rfl|rfl
    · exact a
    exact b)
  have := QuietRoutes.cleanPair79 p (.inr t)
  omega

/-- At 77 or below only two three-block patterns could remain. -/
theorem twoTrios (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3) :
    affected F = [0,2,3] ∨ affected F = [0,2,7] := by
  by_cases b : [0,3] ⊆ affected F
  · exact .inl (threeWithBoth p l n b)
  have a := classify F n (mustCross p (by omega)) b (excluded p l)
    (fun w => by have := last237 p w;omega) (fun w => by have := last357 p w;omega)
    (fun w => by have := last235cost p w;omega) (fun w => by have := last056 p w;omega)
  have t := twoOrBoth p (by omega)
  rcases a with s|s|s|s|s
  · exact .inr s
  · rw [s] at t;simp at t
  · rw [s] at t;simp at t
  · have := last356 p (by rw [s];decide);omega
  rw [s] at t;simp at t

theorem threeAt77 (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length ≤ 3) :
    F.length = 77 ∧ (affected F = [0,2,3] ∨ affected F = [0,2,7]) ∧
    Floor51 F ∧ Joint.paid F 4 = 0 ∧ 2 ∈ branchBlocks F ∧
    (over F = 2 → doublePosition F) := by
  have := spread77 p l
  have s := twoTrios p l (by omega)
  have c : Clean F [5,6] := cleanOf F (by decide) (List.Subset.refl _) (by
    rcases s with h|h <;> rw [h] <;> decide)
  have t := QuietRoutes.clean56At77 p l c
  exact ⟨t.1,s,t.2⟩

/-- This bound holds on the original submitted list of gates. -/
theorem fourAt76 (ok : Computes F) (l : F.length ≤ 76) :
    4 ≤ (affected F).length := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  apply Nat.le_of_not_gt;intro n
  have := (threeAt77 p (by omega) (by omega)).1
  omega

theorem throughThree (ok : Computes F) (n : (affected F).length ≤ 3) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have := fourAt76 ok (by omega)
  omega

theorem at97 (ok : Computes F) (l : F.length ≤ 76) (c : routedCost F = 97) :
    (affected F).length = 4 ∧ (branchBlocks F).length = 0 ∨
    (affected F).length = 4 ∧ (branchBlocks F).length = 1 ∧
      QuietRoutes.Plan88 F ∧ branchBlocks F = [2] := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have := fourAt76 ok l
  have := Trail.pressure p
  by_cases a : (branchBlocks F).length = 0
  · exact .inl ⟨by omega,a⟩
  have s := QuietRoutes.planOfSat (equalityCase p (by omega))
  have t := (QuietRoutes.tightPlan ok l s).branch
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp (show (branchBlocks F).length = 1 by omega)
  rw [h] at t
  simp only [List.mem_singleton] at t
  exact .inr ⟨by omega,by omega,s,by rw [h,t]⟩
end
end MC.Cut.Strip.Fold.Triad.Core
