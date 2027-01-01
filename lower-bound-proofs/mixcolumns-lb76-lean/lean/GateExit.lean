import GateFront
import Shear
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming highOnly)
open Triple (quiet)
open TwoGap
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
open Innovations (sums)

theorem exit2 (p : Computes F) (m : g ∈ F) (y : val g ∈ primary (col 2))
    (a : quiet g.1 ≠ true ∨ quiet g.2 ≠ true) : (4 : Mask) ∈ boundary F := by
  have e : (primary (col 2)).all (fun x => tag x == 4) := by native_decide
  rw [← beq_iff_eq.mp (List.all_eq_true.mp e _ y)]
  exact touch p m a

theorem fifteen (p : Computes F) (m : (4 : Mask) ∈ boundary F) :
    15 ≤ (F.filter incoming).length :=
  rank (W := [4]) p (by intro y h; rwa [List.mem_singleton.mp h]) (by decide)

theorem constrained (p : Computes F) (m : (4 : Mask) ∈ boundary F)
    (n : (F.filter incoming).length ≤ 15) (b : x ∈ boundary F) : x = 0 ∨ x = 4 := by
  apply Classical.byContradiction;intro h
  have sub : [0,4,x] ⊆ boundary F := by
    intro y t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl
    · exact zero F
    · exact m
    exact b
  have l := capacity p sub (by simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil];bv_decide)
  have a := fifteen p m
  rw [show (F.filter incoming).length - 14 = 1 by omega] at l
  contradiction

def visible (F : List Gate) := (F.filter fun g => !Triple.quiet (val g)).length

theorem fee (p : Routes.Valid F) :
    (F.filter incoming).length + 31 ≤ visible F ∧
    ((F.filter Triple.helper).length ≤ 10 → (F.filter incoming).length + 33 ≤ visible F) := by
  have := Seventh.counts F
  have := TwoGap.joint26 p
  have o (n : (F.filter Triple.helper).length ≤ 10) :
      (F.filter incoming).length + 33 ≤ visible F := by
    have := Shear.seven p n
    unfold visible;omega
  refine ⟨?_,o⟩
  by_cases n : (F.filter Triple.helper).length ≤ 10
  · have := o n;omega
  have := TwoGap.highFour p
  have := Triple.sixteen p
  have := Triple.extraCost F
  unfold visible;omega

end MC.Cut.Strip.Fold.Triad.Exterior
