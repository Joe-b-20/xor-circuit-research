import FreeContact
import Incidence
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
open MC.Bipolar (distinctKeys scored lowTargets)
def needScore (n : Nat) := if n = 0 then 12 else if n = 1 then 8 else if n = 2 then 5 else 0

theorem incidenceScore (p : Valid F) (s : Triple.Pair i j)
    {α : Type} (U : List α) (f b : α → Nib)
    (c : ∀ h ∈ M F i j, ∃ v ∈ U, f v = nib i (val h) ∧ b v = nib j (val h)) :
    2 * needScore (F.filter (own j)).length ≤ 2 * (distinctKeys f U).length +
      (U.length - (distinctKeys b U).length + 1) * (U.length - (distinctKeys b U).length) := by
  let proj (v : MC.Side.Val) := v.extractLsb' 0 4
  let H := P F i j
  have valid : ∀ h ∈ H, h ∉ MC.Side.base ++ MC.Side.targets := by
    intro h m
    obtain ⟨g,r,rfl⟩ := List.mem_map.mp m
    have z := (Bool.and_eq_true_iff.mp (List.mem_filter.mp r).2).1
    intro q
    simp [aux,q] at z
  have l : needScore (F.filter (own j)).length ≤ (untouched H).length := by
    have k := untouchedCount H valid
    have x : H.length ≤ (F.filter (own j)).length := by
      rw [show H = P F i j by rfl,P,List.length_map]
      exact pureLeOwn s F
    unfold needScore
    split <;> repeat' first | omega | split | split at k
  have d : ((untouched H).map proj).Sublist (ports.map proj) := List.filter_sublist.map proj
  have nd := List.Nodup.sublist d (show (ports.map proj).Nodup by unfold proj;decide)
  have ne : (0 : Nib) ∉ (untouched H).map proj := fun v =>
    (show (0 : Nib) ∉ ports.map proj by unfold proj;decide) (d.subset v)
  have cover : ∀ t ∈ (untouched H).map proj, scored f b U t := by
    intro t m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
    obtain ⟨mw,q⟩ := List.mem_filter.mp mw
    have z : ∀ h ∈ P F i j, w ^^^ h ∉ freeSet F i j := by
      intro h r k
      have eq : (P F i j).any (fun h => (freeSet F i j).contains (w ^^^ h)) = true :=
        List.any_eq_true.mpr ⟨h,r,List.contains_iff_mem.mpr k⟩
      change (!(P F i j).any (fun h => (freeSet F i j).contains (w ^^^ h))) = true at q
      rw [eq] at q;contradiction
    have h : scored (sideLow i) (sideLow j) (M F i j) (proj w) := by
      rcases List.mem_append.mp mw with e|e
      · have u : proj w ∈ unitNibs ∧ ((0 : Nib) ++ proj w) = w :=
          (show ∀ y ∈ ([1,2,4,8] : List MC.Side.Val), proj y ∈ unitNibs ∧
            ((0 : Nib) ++ proj y) = y by unfold proj;native_decide) w e
        exact openUnit p s _ u.1 (by rw [u.2];exact z)
      exact rawGoal p s w e z
    rcases h with ⟨g,h,k⟩|⟨g,h,r,q,e,k⟩
    · obtain ⟨x,u,l,_⟩ := c _ h
      exact .inl ⟨x,u,l.trans k⟩
    obtain ⟨x,u,l,w⟩ := c _ h
    obtain ⟨y,n,d,z⟩ := c _ q
    exact .inr ⟨x,u,y,n,w.trans (e.trans z.symm),by rw [l,d];exact k⟩
  have bound := MC.Bipolar.scoredBound f b nd ne cover
  rw [List.length_map] at bound
  exact Nat.le_trans (Nat.mul_le_mul_left _ l) bound
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
