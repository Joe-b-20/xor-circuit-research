import SevenDemand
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

def Survivor (F : List Gate) (r s : Nat) (X : Mask) :=
  ∃ a, Double F s a ∧ ∃ u v,
    Twin F r s u v X a.2.1 a.2.2 ∧ Stress F r s u v (val a.2)

theorem reduce (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (k : Cases F r s 7 X) (l : F.length ≤ 77) : Survivor F r s X := by
  obtain ⟨a,h,three,_,_,u,up,v,vp,diff,ly,lz,_⟩ := lastCase floor p ind k l
  have e : r ≠ s := by
    intro eq;have w := k.count
    simp [eq,h.1] at w
  obtain ⟨b,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [k.count];decide)
  have lane : Ripple.InStripe F r 7 := by
    intro a w;rw [k.left _ w];exact k.x
  have z : Twin F r s u v X a.2.1 a.2.2 := by
    refine ⟨p,k,district p lane m,e,up,vp,diff,ly,lz,three,?_⟩
    intro j mj;rw [h.1] at mj;rw [List.mem_singleton.mp mj,h.2.2.1];rfl
  exact ⟨a,h,u,v,z,z.demand floor l⟩

theorem Stress.counts {D : Mask} (z : Stress F r s u v D) :
    4 ≤ (bridges F s D).length ∧
    (F.length + penalty F ≤ 76 → 83 ≤ F.length + penalty F + (bridges F s D).length ∧
      72 + (available F (shared s u v)).length ≤ F.length + penalty F) ∧
    (r ≠ 2 → 85 ≤ F.length + (bridges F s D).length ∧
      74 + (available F (shared s u v)).length ≤ F.length) := by
  have := z.wires;have h := z.stage
  refine ⟨Nat.le_trans z.low z.wires,fun l => ?_,fun e => ?_⟩
  · have := z.tight l;omega
  have := z.outer e;omega

end Seven
end Triad
end
end MC.Cut.Strip.Fold
