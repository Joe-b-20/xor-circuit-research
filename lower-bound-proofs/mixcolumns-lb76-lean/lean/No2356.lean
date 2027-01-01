import FourBlocks
import FourStripes

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
open Bundle.Stage
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- The surviving clean routes 0, 1 and 7 cost at least 33 gates not
already counted among the wires that meet stripes 2 through 5. -/
theorem clean017 (p : Valid F) (c : Clean F [0,1,7]) :
    33 + (F.filter (MC.Peel.active (MC.Peel.four 2))).length ≤ F.length := by
  let A := fun g : Gate => val g &&& (stripe 2 ||| stripe 3 ||| stripe 4 ||| stripe 5) != 0
  let P := fun g : Gate => A g && !(stage F).contains (val g)
  have s : [0,1,7] ⊆ positions := by decide
  have b := separate p s (by decide) c P (by
    intro g m q
    obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp q
    have v : val g ∉ stage F := by simpa using e
    rintro (x|⟨i,a,u⟩)
    · exact v x
    have y := inside p s c m a u
    have z := (show ∀ j ∈ [0,1,7], Lens.window j &&&
      (stripe 2 ||| stripe 3 ||| stripe 4 ||| stripe 5) = 0 by decide) i a
    unfold seeAt at y
    exact bne_iff_ne.mp d (by bv_decide))
  have cnt (G : List Gate) : (G.filter A).length ≤ (G.filter P).length +
      (G.filter (Joint.used (stage F) 2)).length +
      (G.filter (Joint.used (stage F) 3)).length +
      (G.filter (Joint.used (stage F) 4)).length +
      (G.filter (Joint.used (stage F) 5)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have z : A g → P g ∨ Joint.used (stage F) 2 g ∨ Joint.used (stage F) 3 g ∨
          Joint.used (stage F) 4 g ∨ Joint.used (stage F) 5 g := by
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
  have l := planSize F [0,1,7]
  have k := cnt F
  have t := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at t
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b l t
  have v := Lens.validPlan p
  have u := (Bundle.Stage.headCost v).1
  have j : 12 ≤ blockCost (plan F) 7 + gain (plan F) 6 := (linkCost v (i:=7) (by decide)).2.1
  have z : gain (plan F) 6 ≤ Joint.paid F 6 := (Bundle.Stage.charge v (i:=6) (by decide)).1
  change 21 ≤ Bundle.size (plan F) 0 + Joint.paid F 0 + (Bundle.size (plan F) 1 + Joint.paid F 1) at u
  change 12 ≤ Bundle.size (plan F) 7 + Joint.paid F 7 + gain (plan F) 6 at j
  change 33 + (F.filter A).length ≤ F.length
  unfold Joint.paid at t z u j
  omega

theorem last2356 (p : Valid F) (sub : affected F ⊆ [2,3,5,6]) : 77 ≤ F.length := by
  have := clean017 p (cleanOf F (by decide) sub (by decide))
  have := MC.Peel.support2345 p.ok
  omega

/-- At least one of the first and last block must be affected at 76 gates. -/
theorem wrapAt76 (ok : Computes F) (l : F.length ≤ 76) :
    0 ∈ affected F ∨ 7 ∈ affected F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  apply Classical.byContradiction
  intro n
  have sub : affected F ⊆ [2,3,5,6] := by
    intro i m
    have e := (List.mem_filter.mp m).1
    simp [blocks] at e
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (n (.inl m))
    · decide
    · decide
    · decide
    · decide
    exact False.elim (n (.inr m))
  have := last2356 p sub;omega
end
end MC.Cut.Strip.Fold.Triad.Physical
