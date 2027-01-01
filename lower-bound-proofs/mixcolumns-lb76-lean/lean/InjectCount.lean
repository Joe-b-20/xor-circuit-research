import UniqueHigh
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}

/-- Suppress all pure high-coordinate injections. Each keeps the
    low pair of a prior producer. The surviving list spans by inclusion. -/
theorem injectCount (p : Valid F) (a : (P F 0 3).length = 0) (b : (P F 3 0).length = 0) :
    ∃ U : List (Nib × Nib), (M F 0 3).map (fun g => lowKey (val g)) ⊆ U ∧
      U.length + (F.filter inject7).length ≤ (M F 0 3).length := by
  let retained := (M F 0 3).filter (fun g => !inject7 g)
  refine ⟨retained.map (fun g => lowKey (val g)),?_,?_⟩
  · intro x e
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp e
    obtain ⟨mg,v⟩ := List.mem_filter.mp m
    obtain ⟨z,w⟩ := Bool.and_eq_true_iff.mp v
    have n := bne_iff_ne.mp (Bool.and_eq_true_iff.mp z).2
    have t := bne_iff_ne.mp w
    obtain ⟨h,r,j,k,u,y⟩ := lowSource p (.inl ⟨rfl,rfl⟩) (tailVal (List.mem_map_of_mem mg)) n t
    have d : ¬inject7 h := by
      intro i
      rcases (of_decide_eq_true i).2 with ⟨l,_⟩ | ⟨l,_⟩
      · exact u.elim (fun c => c (Prod.mk.inj l).1) (fun c => c (Prod.mk.inj l).2)
      exact y.elim (fun c => c (Prod.mk.inj l).1) (fun c => c (Prod.mk.inj l).2)
    exact List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨r,by simp [d]⟩,Prod.ext j k⟩
  rw [List.length_map]
  suffices q : ∀ G : List Gate, G ⊆ F → ((M G 0 3).filter (fun g => !inject7 g)).length +
      (G.filter inject7).length ≤ (M G 0 3).length from q F (List.Subset.refl _)
  intro G
  unfold M
  induction G with
  | nil => simp
  | cons g G ih =>
    intro s
    obtain ⟨e,l⟩ := List.cons_subset.mp s
    have r := ih l
    have v : inject7 g → (Triple.helper g && nib 0 (val g) != 0 && nib 3 (val g) != 0) := by
      intro h
      obtain ⟨n,t,u⟩ := injectMixed p a b e h
      exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨n,bne_iff_ne.mpr t⟩,bne_iff_ne.mpr u⟩
    rw [List.filter_cons,List.filter_cons]
    split
    · rw [List.filter_cons]
      grind only [List.length_cons]
    grind only [List.length_cons]

end
end MC.Cut.Strip.Fold.Triad.TwoGap
