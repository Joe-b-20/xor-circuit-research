import JointRead
import AuxFour
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes TwoHoles MC.Dual Joint Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

variable {F : List Gate} {g : Gate}

def rowFee (g : Gate) := (primary (col 2)).contains (val g)

theorem rowBound (p : Valid F) : (F.filter rowFee).length ≤ 4 := by
  have nd : ((F.filter rowFee).map val).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map val) (List.nodup_append.mp (wiresND p.fr)).1
  have sub : (F.filter rowFee).map val ⊆ primary (col 2) := by
    intro x m
    obtain ⟨g,q,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp q).2
  have b := Sharing.length_le nd (fun _ m => sub m)
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at b
  exact b

theorem rowHot (j : rowFee g) : Triple.quiet (val g) ∧ val g &&& TwoHoles.in12 ≠ 0 := by
  have t : (primary (col 2)).all fun x => Triple.quiet x && (x &&& TwoHoles.in12 != 0) := by
    native_decide
  have s := List.all_eq_true.mp t _ (List.contains_iff_mem.mp j)
  simpa only [Bool.and_eq_true,bne_iff_ne] using s

theorem feeHit (h : Triple.quiet (val g)) (n : val g &&& TwoHoles.in12 ≠ 0) :
    rowFee g ∨ TwoHoles.aux2 g := by
  by_cases j : rowFee g
  · exact .inl j
  right
  simp only [TwoHoles.aux2,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨h,n⟩,by simpa [rowFee] using j⟩

theorem twoExits (p : Valid F) (h : (F.filter TwoHoles.aux2).length ≤ 2) :
    2 ≤ (TwoHoles.exits2 F).length := by
  have := fourAux p
  omega

#print axioms rowBound
#print axioms rowHot
#print axioms feeHit
#print axioms twoExits
end MC.Cut.Strip.Fold.Triad.Exterior
