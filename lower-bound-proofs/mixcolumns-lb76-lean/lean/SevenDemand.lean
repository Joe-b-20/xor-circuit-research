import SevenCut
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
namespace Seven
variable {w s u v : Nat} {X Y Z : Mask} {a d : Spot} {f : Nib} {N : Nat}

structure Stress (F : List Gate) (r s u v : Nat) (D : Mask) : Prop where
  cfg : options s u v
  face : ¬Face r u v
  low : 4 ≤ (listOf F s (shared s u v)).length
  tight : F.length + penalty F ≤ 76 → 83 ≤ F.length + penalty F + (listOf F s (shared s u v)).length
  outer : r ≠ 2 → 85 ≤ F.length + (listOf F s (shared s u v)).length
  wires : (listOf F s (shared s u v)).length ≤ (bridges F s D).length
  stage : (listOf F s (shared s u v)).length + (available F (shared s u v)).length ≤ 11
  originals : ∀ a ∈ listOf F s (shared s u v),
    a ∉ atoms4 ∧ physical F s D (spread (shared s u v) a)

theorem Twin.demand (q : Twin F r s u v X Y Z) (floor : Floor88)
    (len : F.length ≤ 77) : Stress F r s u v (Y ^^^ Z) := by
  let k := shared s u v
  let L := listOf F s k
  have sp := keyIn s u v
  have cut := q.paymentBound floor len
  change 88 ≤ F.length + leftCap F r + payment L.length at cut
  have budget := penaltyBudget q.main.rich len
  have low : 4 ≤ L.length := by unfold payment leftCap at cut;split at cut <;> split at cut <;> omega
  have om (a) (m : a ∈ L) := (inSet (Needed F s k) a).mp m
  obtain ⟨b,h⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  have z := q.right (om b h).1 (om b h).2
  have fact (a) (m : a ∈ L) : a ∉ atoms4 ∧ physical F s (Y ^^^ Z) (spread k a) :=
    ⟨q.noUnits sp _ (om a m),(q.right (om a m).1 (om a m).2).2.2.2⟩
  have nd : L.Nodup := (show keys.Nodup by decide).filter _
  refine ⟨z.2.1,z.1,low,?_,?_,?_,?_,fact⟩
  · intro l;change 83 ≤ F.length + penalty F + L.length
    unfold payment leftCap at cut;split at cut <;> split at cut <;> omega
  · intro e;change 85 ≤ F.length + L.length
    unfold payment leftCap at cut;rw [if_neg e] at cut;split at cut <;> omega
  · have sub : L ⊆ (bridges F s (Y ^^^ Z)).map (fun g => nib k (val g ^^^ (Y ^^^ Z))) := by
      intro a m
      have y := (fact a m).2
      obtain ⟨_,g,mg,o,_⟩ := (fact a m).2
      have eq : val g ^^^ (Y ^^^ Z) = spread k a := by bv_decide
      have it : g ∈ bridges F s (Y ^^^ Z) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true (by rw [eq];exact y)⟩
      refine List.mem_map.mpr ⟨g,it,?_⟩
      change nib k (val g ^^^ (Y ^^^ Z)) = a
      rw [eq]
      exact (show ∀ j ∈ positions, ∀ a : Nib, nib j (spread j a) = a by native_decide) _ sp a
    have num := subLen nd sub
    rw [List.length_map] at num;exact num
  let test := fun a => (stage F).contains (spread k a)
  have sub : L ⊆ nonUnits.filter (fun a => !test a) := by
    intro a m
    have e := (fact a m).1
    have f : spread k a ∉ stage F := fun g => (om a m).2 (List.mem_cons_of_mem _ g)
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨allKeys a,by simp [e]⟩,by simp [test,f]⟩
  have sum (S : List Nib) : (S.filter test).length + (S.filter fun a => !test a).length = S.length := by
    induction S with
    | nil => rfl
    | cons a S ih =>
      cases h : test a <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,List.length_cons] <;> omega
  have j := sum nonUnits
  have n : nonUnits.length = 11 := by decide
  have w := subLen nd sub
  change L.length + (nonUnits.filter test).length ≤ 11
  omega

end Seven
end Triad
end
end MC.Cut.Strip.Fold
