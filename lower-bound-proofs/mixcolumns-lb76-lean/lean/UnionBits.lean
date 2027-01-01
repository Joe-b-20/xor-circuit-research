import UnionLocal
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {i : Nat} {h k : Mask}
theorem covered (p : Duality t F T U) (s : Twins t F h k) (z : Mask)
    (m : (project (site t h)).lit z) :
    responds t (bucket t h) z = true ∨ responds t (bucket t k) z = true := by
  have a := List.all_eq_true.mp (filledAll t) _ (s.mem p)
  unfold filledAt at a
  rw [loc_duo] at a
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp a
  have b := List.all_eq_true.mp f _ (covers z (site t h))
  have ne : (project (site t h)).key z ≠ 0 := of_decide_eq_true m
  rcases Bool.or_eq_true_iff.mp b with x|x
  · exact .inl (up z (Bool.and_eq_true_iff.mp e).1 ((Bool.or_eq_true_iff.mp x).resolve_left
      (fun g => ne (beq_iff_eq.mp g))))
  exact .inr (up z (Bool.and_eq_true_iff.mp e).2 x)
#print axioms MC.Footprint.covered
end MC.Footprint
