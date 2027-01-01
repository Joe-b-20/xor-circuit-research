import GateTable
import ShearFour
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Seventh (incoming highOnly)
open Triple (quiet)
open TwoGap
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {R : Word}

theorem baseCost (p : Valid F) :
    31 ≤ (F.filter Triple.live).length + (F.filter highOnly).length ∧
    ((F.filter Triple.helper).length ≤ 10 →
       33 ≤ (F.filter Triple.live).length + (F.filter highOnly).length) := by
  have v := joint26 p
  have h := highFour p
  have a := Triple.sixteen p
  have b := Triple.extraCost F
  have q := Shear.seven p
  by_cases n : (F.filter Triple.helper).length ≤ 10
  · have := q n;omega
  exact ⟨by omega,fun j => (n j).elim⟩

/-- Entry costs are counted on the original program, including any
repetitions. Only the interior-gate lower bounds use copy elimination. -/
theorem allFees (p : Computes F) :
    (F.filter incoming).length + 31 ≤ visible F ∧
    ((F.filter Triple.helper).length ≤ 10 → (F.filter incoming).length + 33 ≤ visible F) := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (p.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have v : Valid G := ⟨h,c⟩
  have mono (f : Gate → Bool) : (G.filter f).length ≤ (F.filter f).length :=
    (s.filter f).length_le
  obtain ⟨a,b⟩ := baseCost v
  have := mono Triple.live
  have := mono highOnly
  have := mono Triple.helper
  have := Seventh.counts F
  unfold visible
  refine ⟨by omega,fun u => ?_⟩
  have := b (by omega)
  omega

def hard (R : Word) (g : Gate) := R.contains (val g) && quiet g.1 && quiet g.2

theorem hardCost (p : Computes F) (nd : R.Nodup) (o : R ⊆ outputs) (z : ∀ x ∈ R, x ∉ inputs) :
    R.length ≤ (captured F R).length + (F.filter (hard R)).length := by
  let f := fun x => (boundary F).contains (tag x)
  have sub : R.filter (fun x => !f x) ⊆ (F.filter (hard R)).map val := by
    intro x m
    obtain ⟨u,b⟩ := List.mem_filter.mp m
    obtain ⟨g,v,rfl⟩ := List.mem_map.mp ((List.mem_append.mp (p.2 x (o u))).resolve_right (z _ u))
    have k (t : quiet g.1 ≠ true ∨ quiet g.2 ≠ true) : False := by
      have r : f (val g) = true := List.contains_iff_mem.mpr (touch p v t)
      rw [r] at b;contradiction
    have l : quiet g.1 := Classical.byContradiction (fun e => k (.inl e))
    have r : quiet g.2 := Classical.byContradiction (fun e => k (.inr e))
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨v,by simp [hard,u,l,r]⟩)
  have len (S : Word) : S.length = (S.filter f).length + (S.filter (fun x => !f x)).length := by
    induction S with
    | nil => rfl
    | cons x xs ih =>
      rw [List.filter_cons,List.filter_cons]
      cases v : f x <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,
        if_true,if_false,List.length_cons] <;> omega
  have h := Sharing.length_le (nd.filter _) (fun _ m => sub m)
  rw [List.length_map] at h
  exact Nat.le_trans (Nat.le_of_eq (len R)) (Nat.add_le_add (Nat.le_refl _) h)

theorem hardRows (p : Computes F) :
    12 ≤ (captured F localRows).length + (F.filter (hard localRows)).length ∧
    8 ≤ (captured F shortRows).length + (F.filter (hard shortRows)).length := by
  constructor
  · have t := hardCost (R:=localRows) p (by native_decide) (by native_decide)
      (fun _ m => of_decide_eq_true (List.all_eq_true.mp
        (show localRows.all fun x => decide (x ∉ inputs) by native_decide) _ m))
    rw [show localRows.length = 12 by decide] at t;exact t
  have t := hardCost (R:=shortRows) p (by native_decide) (by native_decide)
      (fun _ m => of_decide_eq_true (List.all_eq_true.mp
        (show shortRows.all fun x => decide (x ∉ inputs) by native_decide) _ m))
  rw [show shortRows.length = 8 by decide] at t;exact t

/-- Two additive prices on the actual visible gate count. -/
theorem price (p : Computes F) :
    45 + cost (captured F localRows).length ≤ visible F ∧
    45 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ visible F ∧
    ((F.filter Triple.helper).length ≤ 10 →
      47 + cost (captured F localRows).length ≤ visible F) := by
  obtain ⟨a,b⟩ := table p
  obtain ⟨c,d⟩ := allFees p
  exact ⟨by omega,by omega,fun h => by have := d h;omega⟩

theorem atFloor (p : Valid F) (l : visible F ≤ 45) :
    (F.filter Triple.helper).length = 11 ∧ (F.filter incoming).length = 14 ∧
    (F.filter highOnly).length = 4 ∧ 4 ≤ (TwoGap.M F 0 3).length ∧
    (captured F localRows).length = 0 ∧ 12 ≤ (F.filter (hard localRows)).length := by
  have f := Seventh.counts F
  have v := fourteen p.ok
  have h := highFour p
  have a := Triple.sixteen p
  have b := Triple.extraCost F
  have q := (allFees p.ok).2
  have r := (price p.ok).1
  unfold visible at l q r
  have d : (F.filter Triple.helper).length = 11 := by
    by_cases t : (F.filter Triple.helper).length ≤ 10
    · have := q t;omega
    omega
  have y : (captured F localRows).length = 0 := by
    unfold cost at r
    split at r
    · assumption
    repeat' first | omega | split at r
  have := (hardRows p.ok).1
  exact ⟨d,by omega,by omega,Shear.four p (by left;exact ⟨rfl,rfl⟩) (by omega) (by omega),y,by omega⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
