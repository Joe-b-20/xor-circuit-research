import AuxQuiet
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}


private def auxImages (F : List Gate) := (F.filter aux2).map fun g => image (val g)

private theorem readyAux (m : y ∈ primary (col 2))
    (u : x ∈ wires F) (r : Triple.quiet x) (d : stamp F x < stamp F y) :
    MC.Gift.rankReady (time2 F) (image y) (image x) ∨ image x ∈ auxImages F := by
  by_cases z : x ∈ primary (col 2)
  · left;right
    refine ⟨?_,by rw [timeSame F z,timeSame F m];exact d⟩
    exact of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all (fun a => decide (image a = 227 ∨ image a = 214 ∨ image a = 188 ∨ image a = 121)) by native_decide) x z)
  by_cases e : image x = 0
  · exact .inl (.inl (.inl e))
  rcases List.mem_append.mp u with v|v
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp v
    have n : val g &&& in12 ≠ 0 := by
      unfold image nib at e
      unfold in12 stripe
      bv_decide
    have k : g ∈ F.filter aux2 := List.mem_filter.mpr ⟨h,by
      simp only [aux2,Bool.and_eq_true,bne_iff_ne]
      exact ⟨⟨r,n⟩,by simpa using z⟩⟩
    exact .inr (List.mem_map_of_mem k)
  unfold MC.Gift.rankReady MC.Gift.ready
  exact .inl (.inl (of_decide_eq_true (List.all_eq_true.mp (show inputs.all (fun a => decide (image a = 0 ∨ image a = 1 ∨ image a = 2 ∨ image a = 4 ∨ image a = 8 ∨ image a = 16 ∨ image a = 32 ∨ image a = 64 ∨ image a = 128)) by native_decide) _ v)))

theorem fourAux (p : Valid F) : 4 ≤ (exits2 F).length + (F.filter aux2).length := by
  apply Nat.le_of_not_gt
  intro z
  let H := (exits2 F).map (fun g => image (val g)) ++ auxImages F
  obtain ⟨u,v,w,d⟩ := pad H (by simp only [H,auxImages,List.length_append,List.length_map];omega)
  apply MC.Gift.exclude u v w (time2 F)
  intro t m
  rw [←show (primary (col 2)).map image = MC.Gift.targets by native_decide] at m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,k,rfl⟩ := hasGate p h
  by_cases y : Triple.quiet g.1
  · obtain ⟨l,r⟩ := Flow.parents p k
    obtain ⟨e,f⟩ := stampEarly p.ok.1 p.fr k
    have bb (x) (hx : x ∈ auxImages F) := d x (List.mem_append.mpr (.inr hx))
    refine ⟨image g.1,image g.2,?_,(readyAux h l y e).imp_right (bb _),
      (readyAux h r ((quietSame2 h).symm.trans y) f).imp_right (bb _)⟩
    unfold image val;rw [nibXor,nibXor,BitVec.xor_append]
  exact ⟨image (val g),0,by simp,.inr (d _ (List.mem_append.mpr
      (.inl (List.mem_map_of_mem (f:=fun e => image (val e)) (exitOf k h y))))),.inl (.inl (.inl rfl))⟩


theorem smallAux (p : Valid F) (lt : (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 17) :
    (F.filter aux2).length ≤ 2 := by
  have := Exterior.fourteen p.ok
  have := fourAux p
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have := Exterior.fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  omega

#print axioms fourAux
#print axioms smallAux
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
