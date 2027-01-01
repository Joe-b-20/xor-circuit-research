import RouteCore
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
theorem hasBasis (p : Valid F) (s : delta F 1 = 0) : spans (diagIn (ground F)) := by
  let J := (pool F).filter (usedAt F 1)
  have a : spans (diagIn J) := by
    obtain ⟨Q,w,o,v⟩ := insideRun p (j:=1) (by decide)
    apply forceBasis (Back.purePlus p.fr) _ w o
    · rw [Back.bookUnit]
      have y : feeAt (stage F) 1 = L Kind.first (book 1 (stage F)) := by
        rw [feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero]
      rw [delta,y,show billAt 1 = 14 by decide] at s
      omega
    have y := (boxInfo (stage F) 1 F).2.1
    rw [if_pos (by decide)] at y
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inl List.mem_cons_self
    exact (y _ (List.mem_filter.mp t).1).imp_left fun b => List.mem_cons_of_mem _ b

  have v : diagIn J ⊆ diagIn (ground F) := by
    intro x m
    obtain ⟨k,d⟩ := List.mem_filter.mp m
    obtain ⟨l,r⟩ := List.mem_filter.mp (List.contains_iff_mem.mp d)
    exact List.mem_filter.mpr ⟨k,List.contains_iff_mem.mpr (List.mem_filter.mpr
      ⟨(poolFacts p.fr).2.1 l,borrowed (i:=0) (.inl rfl) l r⟩)⟩
  have mo : ∀ A B : Word, A ⊆ B → sums A ⊆ sums B := by
    intro A B
    induction A with
    | nil => intro _ x m;simp [Innovations.sums] at m;rw [m];exact Innovations.zero _
    | cons x A ih =>
      intro h y m
      obtain ⟨d,u⟩ := List.cons_subset.mp h
      rw [Innovations.sums] at m
      rcases List.mem_append.mp m with b|b
      · exact ih u b
      obtain ⟨_,t,rfl⟩ := List.mem_map.mp b
      exact Innovations.add (memberSum d) (ih u t)
  apply List.all_eq_true.mpr
  intro x m
  exact List.contains_iff_mem.mpr (mo _ _ (List.map_subset high v)
    (List.contains_iff_mem.mp (List.all_eq_true.mp a _ m)))

end
end MC.Cut.Strip.Routes
