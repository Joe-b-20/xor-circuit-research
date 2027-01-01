import SeventhStage
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 440000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
theorem fiveHigh (p : Routes.Valid F) (h : 1 ≤ Joint.paid F 7) :
    5 ≤ (F.filter highOnly).length := by
  obtain ⟨x,m,y,u,z,v,rfl,l,s⟩ := initialHigh p h
  have info : inputs.all (fun a => inputs.all (fun b => decide (a ≠ b → (a ^^^ b) &&& stripe 7 = a ^^^ b →
      shape.key (a ^^^ b) ≠ 0 ∧ shape.key (a ^^^ b) ∉ inputs.map shape.key ∧
      shape.key (a ^^^ b) &&& (stripe 0 ||| stripe 3) = 0 ∧ shape.key (a ^^^ b) ∉ sig7))) := by native_decide
  simp only [List.all_eq_true,decide_eq_true_eq] at info
  obtain ⟨e,f,q,r⟩ := info _ u _ v l s
  have cap : (primary (col 7)).all (fun a =>
      decide (shape.key a ≠ 0 ∧ shape.key a ∉ inputs.map shape.key ∧
      shape.key a &&& (stripe 0 ||| stripe 3) = 0)) := by native_decide
  have nd : (shape.key (y ^^^ z)::sig7).Nodup :=
    List.nodup_cons.mpr ⟨r,by native_decide⟩
  have inc : (shape.key (y ^^^ z)::sig7) ⊆ (F.filter highOnly).map (fun g => shape.key (val g)) := by
    intro a j
    rcases List.mem_cons.mp j with rfl|b
    · exact signature p m e f q
    obtain ⟨t,d,rfl⟩ := List.mem_map.mp b
    obtain ⟨c,i,j⟩ := of_decide_eq_true (List.all_eq_true.mp cap _ d)
    exact signature p (p.ok.2 _ (RankEdit.over 7 (by decide) d)) c i j
  have := subLen nd inc
  rw [List.length_cons,show sig7.length = 4 by decide,List.length_map] at this
  exact this
end
end MC.Cut.Strip.Fold.Triad.Seventh
