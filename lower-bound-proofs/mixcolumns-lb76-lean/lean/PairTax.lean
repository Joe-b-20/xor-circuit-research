import PairSaved
import PairDelta
import PairCost
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

def sample (w : Nat) (a b c : Nib) (i : Nat) :=
  taxes i (unitAt w (if i=3 then a else if i=7 then b else 0) c)

theorem ignores : ∀ i ∈ positions, i ≠ 0 → i ≠ 3 → i ≠ 7 →
    ∀ w ∈ positions, ∀ a b : Nib, taxes i (unitAt w a b) = taxes i (unitAt w 0 b) := by
  native_decide

def allowance (w : Nat) (c : Nib) :=
  if c = 0 then 0 else if dropHigh w ∧ ev c then 6 else 5

theorem priced : ∀ w ∈ positions, w ≠ 7 → ∀ a b c : Nib, (b = 0 ∨ ev b) →
    (positions.map (sample w a b c)).sum ≤ (if a = 0 then 0 else 1) +
      (if b = 0 then 0 else 2) + allowance w c := by native_decide

def chargesFor (F : List Gate) (X Y : Mask) (w i : Nat) :=
  taxes i (pert F X Y w i)

theorem taxed (q : Duo F X Y w) :
    (positions.map (chargesFor F X Y w)).sum ≤ saved F X Y +
      (if seenX F X Y 7 then 1 else 0) +
      (if seenY F X Y then (if dropHigh w ∧ ev (nib w Y) then 5 else 4) else 0) := by
  let a := nib 7 (xMask F X Y 3)
  let b := nib 7 (xMask F X Y 7)
  let c := nib w (yMask F X Y)
  have eq : positions.map (chargesFor F X Y w) = positions.map (sample w a b c) := by
    apply List.map_congr_left
    intro i s
    unfold chargesFor pert sample
    by_cases d : i=0
    · subst i; simp [xMask,noZero q,c,nib0]
    by_cases t : i=3
    · subst i; rfl
    by_cases r : i=7
    · subst i; rfl
    rw [if_neg t,if_neg r];exact ignores i s d t r w q.pos _ _
  have v : b=0 ∨ ev b := by
    unfold b xMask; split; exact .inr q.even;exact .inl (nib0 _)
  have r := priced w q.pos q.nw a b c v
  have y := account q
  rw [eq]; apply Nat.le_trans r
  have e₁ : (if a = 0 then 0 else 1) ≤ num (seenX F X Y 3) := by
    by_cases k : seenX F X Y 3
    · simp only [num,if_pos k];split <;> omega
    simp [a,xMask,k,nib0]
  have e₂ : (if b = 0 then 0 else 2) ≤ num (seenX F X Y 7) + (if seenX F X Y 7 then 1 else 0) := by
    by_cases k : seenX F X Y 7
    · simp only [num,if_pos k];split <;> omega
    simp [b,xMask,k,nib0]
  have e₃ : allowance w c ≤ num (seenY F X Y) +
      (if seenY F X Y then (if dropHigh w ∧ ev (nib w Y) then 5 else 4) else 0) := by
    by_cases k : seenY F X Y
    · simp only [allowance,c,yMask,num,if_pos k];split <;> split <;> omega
    simp [allowance,c,yMask,k,nib0]
  omega

end
end MC.Cut.Strip.RankEdit.Pair
