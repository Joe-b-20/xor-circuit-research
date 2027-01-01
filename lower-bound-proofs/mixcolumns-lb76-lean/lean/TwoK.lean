import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
/-- Each distinct root of a given key has its own charged gate, except
    that the key itself can be present directly as an input. -/
theorem twoK {K a b : Mask} (m : a ∈ base F) (n : b ∈ base F)
    (e : key a = K) (q : key b = K) (d : a ≠ b) :
    2 ≤ (F.filter (fun g => charged g && key (val g) == K)).length +
      (if K ∈ inputs then 1 else 0) := by
  let R := (F.filter (fun g => charged g && key (val g) == K)).map val ++
    (if K ∈ inputs then [K] else [])
  have hit (x : Mask) (h : x ∈ base F) (k : key x = K) : x ∈ R := by
    rcases List.mem_append.mp h with l|r
    · obtain ⟨g,t,rfl⟩ := List.mem_map.mp l
      obtain ⟨j,c⟩ := List.mem_filter.mp t
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨j,Bool.and_eq_true_iff.mpr ⟨c,beq_iff_eq.mpr k⟩⟩))
    obtain ⟨u,v⟩ := List.mem_filter.mp r
    have tab : inputs.all fun y => quiet y || key y == y := by native_decide
    have t : quiet x = false := by simpa using v
    have w : key x = x := by simpa [t] using List.all_eq_true.mp tab _ u
    have y := k.symm.trans w
    have z : K ∈ inputs := y.symm ▸ u
    exact List.mem_append_right _ (by simp [z,y.symm])
  have s : [a,b] ⊆ R := by simp [List.cons_subset,hit _ m e,hit _ n q]
  have v : 2 ≤ R.length := subLen (by simp [d] : [a,b].Nodup) (fun _ h => s h)
  unfold R at v
  rw [List.length_append,List.length_map] at v
  split <;> rename_i u <;> simpa [u] using v

#print axioms twoK
end MC.Cut.Strip.Fold.Triad.Exterior
