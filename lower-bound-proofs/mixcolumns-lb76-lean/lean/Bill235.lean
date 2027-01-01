import LastPair

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem bill235 (p : Valid F) (h : affected F ⊆ [2,3,5]) :
    43 + (F.filter (fun g => val g &&& (stripe 2 ||| stripe 3 ||| stripe 4) != 0)).length ≤ F.length := by
  let A := fun g : Gate => val g &&& (stripe 2 ||| stripe 3 ||| stripe 4) != 0
  let P := fun g : Gate => A g && !(stage F).contains (val g)
  have s : [0,1,6,7] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [0,1,6,7], Lens.window j &&& (stripe 2 ||| stripe 3 ||| stripe 4) = 0
      by native_decide) i a
    unfold seeAt at y
    exact bne_iff_ne.mp d (by bv_decide))
  have cnt : ∀ G : List Gate, (G.filter A).length ≤ (G.filter P).length +
      (G.filter (Joint.used (stage F) 2)).length +
      (G.filter (Joint.used (stage F) 3)).length +
      (G.filter (Joint.used (stage F) 4)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      have z : A g → P g ∨ Joint.used (stage F) 2 g ∨
          Joint.used (stage F) 3 g ∨ Joint.used (stage F) 4 g := by
        intro u
        by_cases v : val g ∈ stage F
        · right
          have l := List.contains_iff_mem.mpr v
          simp only [Joint.used,l,Bool.true_and,bne_iff_ne]
          have y := bne_iff_ne.mp u
          bv_decide
        exact .inl (Bool.and_eq_true_iff.mpr ⟨u,by simpa using v⟩)
      simp only [List.filter_cons]
      grind only [List.length_cons]
  have l := planSize F [0,1,6,7]
  have t := Bundle.Stage.clean0167 (validPlan p)
  change 43 + Joint.paid F 2 + Joint.paid F 3 + Joint.paid F 4 + _ ≤ kept F + _ + _ + _ + _ at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l
  have k := cnt F
  change 43 + (F.filter A).length ≤ F.length
  unfold Joint.paid at t
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
