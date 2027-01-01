import SeventhCode
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 160000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim
theorem initialHigh (p : Routes.Valid F) (h : 1 ≤ Joint.paid F 7) :
    ∃ x ∈ wires F, ∃ y ∈ inputs, ∃ z ∈ inputs, x = y ^^^ z ∧ y ≠ z ∧ x &&& stripe 7 = x := by
  obtain ⟨g,t⟩ := List.exists_mem_of_length_pos h
  obtain ⟨k,n,j⟩ := Core.smallest (fun g => g ∈ F.filter (Joint.used (stage F) 7))
    (fun g => stamp F (val g)) g t
  obtain ⟨a,b⟩ := List.mem_filter.mp n
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp b
  have m := List.contains_iff_mem.mp v
  have hi := bne_iff_ne.mp w
  have r := Six.localPure p m 7 (by decide) hi
  have l := (stageInfo p.fr).2.2.2.1 _ a m
  have u (y : Mask) (e : y ∈ stage F) (f : stamp F y < stamp F (val k)) (q : y &&& stripe 7 ≠ 0) : y ∈ inputs := by
    rcases List.mem_append.mp ((stageInfo p.fr).2.1 e) with i|i
    · obtain ⟨d,t,rfl⟩ := List.mem_map.mp i
      exact (Nat.not_le_of_lt f (j d (List.mem_filter.mpr ⟨t,Bool.and_eq_true_iff.mpr
        ⟨List.contains_iff_mem.mpr e,bne_iff_ne.mpr q⟩⟩))).elim
    exact i
  have d := stampEarly p.ok.1 p.fr a
  have s := Core.inputsNonzero p.ok.1 p.fr a
  have A : k.1 &&& stripe 7 ≠ 0 := by
    intro q
    have x := Six.localPure p l.2 7 (by decide) (by unfold val at hi;bv_decide)
    exact s.1 (by unfold val at r;bv_decide)
  have B := Six.localPure p l.1 7 (by decide) A
  exact ⟨val k,(stageInfo p.fr).2.1 m,k.1,u _ l.1 d.1 A,k.2,u _ l.2 d.2 (by unfold val at r;bv_decide),
    rfl,by unfold val at hi;bv_decide,r⟩

end
end MC.Cut.Strip.Fold.Triad.Seventh
