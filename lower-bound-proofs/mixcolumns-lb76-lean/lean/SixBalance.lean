import SixBudget
namespace MC.Cut.Strip.Fold.Triad.Six
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens Flow Trail Portals Harbor Physical Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {g : Gate} {i : Nat}
theorem classFive (p : Valid F) (h : Tight F) (m : g ∈ F) (a : Physical.active 5 g) :
    Joint.used (stage F) 5 g ∨ privateAt F 5 g ∨ finalSix g := by
  have v := bne_iff_ne.mp (show val g &&& stripe 5 != 0 from a)
  have z : quiet (val g) := Classical.byContradiction fun q =>
    v (h.none _ (List.mem_append.mpr (.inl (List.mem_map_of_mem m))) q)
  rcases h.full g m with (u|⟨j,k,w⟩)|u|u
  · exact .inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr u,a⟩)
  · have d := Physical.inside p (by decide) h.clean m k w
    by_cases e : j = 5
    · exact .inr (.inl (e ▸ w))
    have f : Lens.window j &&& stripe 5 = 0 := by
      simp at k;rcases k with rfl|rfl|rfl <;> first | contradiction | decide
    unfold seeAt at d
    exact (v (by bv_decide)).elim
  · simp only [quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at z
    simp [claim,stray,z.1,z.2] at u
  exact .inr (.inr u)

theorem fiveCost (p : Valid F) (h : Tight F) : 11 ≤ Routes.size F 5 + Joint.paid F 5 := by
  have cnt : ∀ G : List Gate, G ⊆ F → (G.filter (Physical.active 5)).length ≤
      (G.filter (Joint.used (stage F) 5)).length + (G.filter (privateAt F 5)).length +
      (G.filter finalSix).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro s
      obtain ⟨m,t⟩ := List.cons_subset.mp s
      have a := classFive p h m
      have b := ih t
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := cnt F (List.Subset.refl _)
  have := activeBound p (k:=5) (by decide)
  have := h.cap
  unfold Routes.size Joint.paid;omega

theorem force036 (p : Valid F) (h : Saturated F) (l : F.length ≤ 76)
    (s : affected F ⊆ [0,3,6]) :
    Tight F ∧ ¬(∀ x ∈ primary (col 6), x &&& stripe 5 ∈ stage F) := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k := Bundle.Stage.floor036 v (by omega)
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 2 (by decide)
  have w := e 5 (by decide)
  have y := e 7 (by decide)
  have c := cleanOf F (by decide : [2,5,7] ⊆ positions) s (by decide)
  have d2 : ¬crosses F 2 := c 2 (by decide)
  have d5 : ¬crosses F 5 := c 5 (by decide)
  have d7 : ¬crosses F 7 := c 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh,
    guaranteed,d2,d5,d7] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have r := locked p c l (by omega)
  refine ⟨r,?_⟩
  intro q
  have b := quota p
  have d := finalCount p
  have j := separateSix p c finalSix (fun _ => finalOutside p c)
  have n := fiveCost p r
  apply Bundle.Stage.noPairs036 v (by omega)
  · simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a];omega
  · simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a];omega
  rw [a];exact q
end
end MC.Cut.Strip.Fold.Triad.Six
