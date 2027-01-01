import SeventhRank
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim
def shape : Code Mask where
  key x := x &&& (stripe 0 ||| stripe 3 ||| stripe 7)
  blank := 0
  cancel := by intro x y;bv_decide

def highOnly (g : Gate) := shape.mix g && !Triple.act (val g)
def sig7 := (primary (col 7)).map shape.key

theorem signature (p : Routes.Valid F) (m : x ∈ wires F)
    (a : shape.key x ≠ 0) (b : shape.key x ∉ inputs.map shape.key)
    (c : shape.key x &&& (stripe 0 ||| stripe 3) = 0) :
    shape.key x ∈ (F.filter highOnly).map (fun g => shape.key (val g)) := by
  obtain ⟨g,d,e⟩ := List.mem_map.mp (shape.first p.ok.1 m a b)
  obtain ⟨n,t⟩ := List.mem_filter.mp d
  have u : Triple.act (val g) = false := by
    rw [←e] at c
    simp only [shape] at c
    simp only [Triple.act,bne_eq_false_iff_eq]
    bv_decide
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨n,by simp [highOnly,t,u]⟩,e⟩

end
end MC.Cut.Strip.Fold.Triad.Seventh
