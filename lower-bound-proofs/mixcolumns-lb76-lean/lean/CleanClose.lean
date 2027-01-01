import ThinBridge
import AlignSeparation
import ThreeProfiles

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes Physical
open Triple (act quiet)
open TwoGap.Shear (odd)

set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- Equality at 33 charged gates would require 26 live gates and
    exactly three even offsets. Separation then forces both sides to
    need six helpers, exceeding the budget of ten. -/
theorem evenCharge34 (p : Valid F)
    (h : ∀ g ∈ F.filter charged, act (val g) → odd (val g) = false) :
    34 ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro low
  have e : evenActive F := evenFromCharged p.ok h
  have := split_charge F
  have := TwoGap.joint26 p
  have := TwoGap.Shear.extra p
  have := evenRank p e
  have sep := TwoGap.tenSeparated p (by omega)
  have := thinTwelve p e (by omega) sep
  have := Triple.sixteen p
  have := Triple.extraCost F
  omega

/-- Project to distinct visible keys, retaining even parity on active
    values. Repeated keys must be paid in addition to the 34 gates. -/
theorem even34 (p : Valid F) (e : evenActive F) :
    34 + over F ≤ (F.filter charged).length := by
  obtain ⟨G,v,_,s⟩ := sub p
  have h : ∀ g ∈ G.filter charged, act (val g) → odd (val g) = false := by
    intro g m j
    obtain ⟨x,q,d⟩ := List.mem_map.mp (s.subset (List.mem_map_of_mem m))
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp q
    rw [←d,oddKey]
    rw [←d,actKey] at j
    exact e _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp f).1)) j
  have w := evenCharge34 v h
  let Y := inputs.filter (fun x => !quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist)
      (MC.Dual.wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append s (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  change ((G.filter charged).map val ++ Y).length + over F ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

/-- All three clean endpoint profiles require charged cost 33 plus
    the repeated keys, contradicting the improved parity bound. -/
theorem clean567_77 (p : Valid F) (cl : Clean F [5,6,7]) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro low
  have b := threeProfiles p (by omega) cl
  have := even34 p b.uniform
  have := b.exactInterior
  omega

#print axioms even34
#print axioms clean567_77
end
end MC.Cut.Strip.Fold.Triad.Exterior
