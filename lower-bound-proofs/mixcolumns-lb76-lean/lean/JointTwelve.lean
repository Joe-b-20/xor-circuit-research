import RightCost
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}

theorem twelve3 (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag) (z : spare3 F tag = 0)
    (s : surplus F tag 4 = 0) : 12 ≤ (F.filter (work F tag)).length := by
  obtain ⟨A,w,_,u,b⟩ := replay p (quiet3 c) (List.Subset.refl _) p.ok.1
  have q := needFour p c z s u
  have l : goals ⊆ wires A := by
    have f : goals = (primary (col 3)).map image ∧
        (primary (col 3)).all (fun x => image x != 0) := by native_decide
    rw [f.1]
    intro x m
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,h⟩ := marked3 p (quiet3 c) d
    exact u _ k h (bne_iff_ne.mp (List.all_eq_true.mp f.2 _ d))
  have v : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  have a := Twelve.twelve w v (List.Subset.refl _) l q
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at a;omega

end MC.Cut.Strip.Joint
