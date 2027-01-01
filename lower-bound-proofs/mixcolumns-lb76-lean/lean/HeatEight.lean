import RowSupport
import ParityFan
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
open Core.Trim TwoHoles

/-- With no auxiliary among the incoming labels, the entries touching
the two stripes are exactly the eight corresponding input units. -/
theorem heatExact (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (bad : ∀ g ∈ F.filter aux2, val g ∉ labels F) :
    (F.filter heated).length = 8 := by
  have sub : (F.filter heated).Sublist (F.filter incoming) := by
    have eq : F.filter heated = (F.filter incoming).filter (fun g => edge g &&& in12 != 0) := by
      rw [List.filter_filter]
      have same : heated = fun g => (edge g &&& in12 != 0) && incoming g := by
        funext g
        exact Bool.and_comm _ _
      rw [same]
    rw [eq];exact List.filter_sublist
  have nd : ((F.filter heated).map edge).Nodup :=
    (sub.map edge).nodup (srcND (safeLabels p out num).1)
  have u : (F.filter heated).map edge ⊆ axes8.map MC.unit := by
    intro x m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,mi,a⟩ := someOn12 (bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mg).2).2)
    exact List.mem_map.mpr ⟨i,mi,(inputBitAvoid p out num bad i mi
      (List.mem_map_of_mem (sub.subset mg)) a).symm⟩
  have v : axes8.map MC.unit ⊆ (F.filter heated).map edge := by
    intro x m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨g,mg,e,b,_⟩ := uniqueInputAvoid p out num bad i mi
    obtain ⟨h,q⟩ := List.mem_filter.mp mg
    have nz : edge g &&& in12 ≠ 0 := by
      intro t
      have r := bitOn12 mi (edge g)
      simp [t,b] at r
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨q,bne_iff_ne.mpr nz⟩⟩,e⟩
  have lo := subLen (show (axes8.map MC.unit).Nodup by decide) v
  have hi := subLen nd u
  rw [List.length_map,List.length_map] at lo hi
  exact Nat.le_antisymm hi lo

theorem heatEight (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0) :
    (F.filter heated).length ≤ 8 := by
  apply Nat.le_of_eq
  apply heatExact p out num
  intro g m
  have := List.length_pos_of_mem m
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
