import DirectRoles
import AnyRouting
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}

def recover (t : MC.Gift.Val) : Mask :=
  if t = 227 then 0x04040602 else if t = 214 then 0x04060204 else
    if t = 188 then 0x06020404 else 0x02040406
def time2 (F : List Gate) (t : MC.Gift.Val) := stamp F (recover t)

theorem timeSame (F : List Gate) (m : x ∈ primary (col 2)) :
    time2 F (image x) = stamp F x := by
  have tab : (primary (col 2)).all (fun x => recover (image x) == x) := by native_decide
  rw [time2,beq_iff_eq.mp (List.all_eq_true.mp tab x m)]

theorem readyParent (p : Valid F) (c : Clean F [5,6,7]) (m : y ∈ primary (col 2))
    (u : x ∈ wires F) (r : Triple.quiet x) (d : stamp F x < stamp F y) :
    MC.Gift.rankReady (time2 F) (image y) (image x) ∨ image x ∈ bank F := by
  by_cases z : x ∈ primary (col 2)
  · left;right
    refine ⟨?_,by rw [timeSame F z,timeSame F m];exact d⟩
    exact of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all (fun a => decide (image a = 227 ∨ image a = 214 ∨ image a = 188 ∨ image a = 121)) by native_decide) x z)
  by_cases e : image x = 0
  · exact .inl (.inl (.inl e))
  rcases List.mem_append.mp u with v|v
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp v
    exact .inr (valueBand p c h r e z)
  unfold MC.Gift.rankReady MC.Gift.ready
  exact .inl (.inl (of_decide_eq_true (List.all_eq_true.mp (show inputs.all (fun a => decide (image a = 0 ∨ image a = 1 ∨ image a = 2 ∨ image a = 4 ∨ image a = 8 ∨ image a = 16 ∨ image a = 32 ∨ image a = 64 ∨ image a = 128)) by native_decide) _ v)))

theorem pad (H : List MC.Gift.Val) (l : H.length ≤ 3) :
    ∃ a b c, ∀ x ∈ H, x = a ∨ x = b ∨ x = c := by
  match H with
  | [] => exact ⟨0,0,0,by simp⟩
  | [a] => exact ⟨a,0,0,by simp⟩
  | [a,b] => exact ⟨a,b,0,by simp⟩
  | [a,b,c] => exact ⟨a,b,c,by simp⟩
  | _::_::_::_::_ => simp at l

theorem fourAtEleven (p : Valid F) (c : Clean F [5,6,7]) (b : fees F ≤ 11) : 4 ≤ (bank F).length := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨u,v,w,d⟩ := pad (bank F) (by omega)
  apply MC.Gift.exclude u v w (time2 F)
  intro t m
  rw [←show (primary (col 2)).map image = MC.Gift.targets by native_decide] at m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,k,rfl⟩ := hasGate p h
  have tab : (primary (col 2)).all fun w => decide (tau w ≠ 0 ∧ Triple.quiet w) := by native_decide
  obtain ⟨a,q⟩ := of_decide_eq_true (List.all_eq_true.mp tab _ h)
  obtain ⟨l,r⟩ := Flow.parents p k
  have same : Triple.quiet g.1 = Triple.quiet g.2 := by
    apply Bool.eq_iff_iff.mpr
    simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
    unfold val at q;bv_decide
  have y : Triple.quiet g.1 := by
    apply Classical.byContradiction;intro n
    apply a;rw [val,tauXor,evenTwo p b l n,evenTwo p b r (fun t => n (same.trans t))];rfl
  obtain ⟨e,f⟩ := stampEarly p.ok.1 p.fr k
  refine ⟨image g.1,image g.2,?_,(readyParent p c h l y e).imp_right (d _),(readyParent p c h r (same.symm.trans y) f).imp_right (d _)⟩
  unfold image val;rw [nibXor,nibXor,BitVec.xor_append]
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
