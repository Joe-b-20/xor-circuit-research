import Floor51

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
namespace Quotient
variable {d : Mask} {B : Word}
theorem endpointFive (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows) (s : Separated d B) :
    Exterior.over F + Exterior.cost (Exterior.captured F localRows).length +
      (F.filter (remaining F d B)).length ≤ 5 + (exceptions F d).length := by
  have p := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have := physical p hd s
  have := (Exterior.overPrice48 ok).1
  omega

theorem noCaptureFive (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (F.filter Seventh.incoming).length ≤ 14) :
    Exterior.over F + (F.filter (remaining F d B)).length ≤ 5 := by
  have a := endpointFive ok l hd s
  have t := (Exterior.table ok).1
  have z : (Exterior.captured F localRows).length = 0 := by
    unfold Exterior.cost at t
    repeat' first | omega | split at t
  have b := exitCharge ok d
  omega

theorem throughFive (ok : Computes F) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (F.filter Seventh.incoming).length ≤ 14)
    (k : 6 ≤ Exterior.over F + (F.filter (remaining F d B)).length) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt; intro l
  have := noCaptureFive ok (by omega) hd s h
  omega
/-- A small number of actual exits is compensated by the rank
payment, irrespective of the number of incoming wires or captured rows. -/
theorem smallExitsFive (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows)
    (s : Separated d B) (h : (exceptions F d).length ≤ 1 ∨
      ((exceptions F d).length ≤ 3 ∧ ∀ x ∈ lowRows, ¬waived F x)) :
    Exterior.over F + (F.filter (remaining F d B)).length ≤ 5 := by
  have p := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have y := physical p hd s
  rcases h with h|⟨h,t⟩
  · have u := endpointFive ok l hd s
    have b := exitCharge ok d
    unfold Exterior.cost at u
    repeat' first | omega | split at u
  have a : exceptions F d ⊆ Exterior.captured F shortRows := by
    intro x u
    obtain ⟨v,w⟩ := List.mem_filter.mp u
    have m : x ∈ localRows := List.erase_subset v
    rw [show localRows = lowRows ++ shortRows from List.append_assoc ..] at m
    have b := (List.mem_append.mp m).resolve_left (fun c => t x c w)
    obtain ⟨g,k,q⟩ := List.any_eq_true.mp w
    obtain ⟨e,j⟩ := Bool.and_eq_true_iff.mp q
    have z := Exterior.touch ok k (by simpa using j)
    rw [beq_iff_eq.mp e] at z
    exact List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩
  have nd : (exceptions F d).Nodup :=
    List.filter_sublist.nodup ((show localRows.Nodup by native_decide).erase d)
  have uy := subLen nd (fun _ m => a m)
  have v := (Exterior.overPrice48 ok).2
  unfold shortCost at v
  repeat' first | omega | split at v

theorem actualFive (ok : Computes F) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (exceptions F d).length ≤ 1 ∨
      ((exceptions F d).length ≤ 3 ∧ ∀ x ∈ lowRows, ¬waived F x))
    (k : 6 ≤ Exterior.over F + (F.filter (remaining F d B)).length) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt; intro l
  have := smallExitsFive ok (by omega) hd s h
  omega

end Quotient
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
