import SpecialRank
import SideDef
import StageIntervals
import PhysicalFamily
import IslandCharge
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens Flow Trail Portals Harbor Physical
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
variable {F : List Gate} {x : Mask} {g : Gate} {i : Nat}

private def claim (F : List Gate) (g : Gate) : Bool :=
  (act (val g) || stray g) && !(stage F).contains (val g)

private theorem windows : ∀ i ∈ [2,5,6,7],
    Lens.window i &&& (stripe 0 ||| stripe 3) = 0 ∧
      (Lens.window i &&& stripe 7 = 0 ∨
       Lens.window i &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0) := by native_decide

private theorem exclude (p : Valid F) (c : Clean F [2,5,6,7])
    (m : g ∈ F) (q : claim F g) : ¬Taken F [2,5,6,7] g := by
  obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp q
  have nz : val g ∉ stage F := by simpa using z
  rintro (s | ⟨i,hi,h⟩)
  · exact nz s
  have w := Physical.inside p (by decide : [2,5,6,7] ⊆ positions) c m hi h
  obtain ⟨u,v⟩ := windows i hi
  unfold seeAt at w
  unfold stray act high ext at a
  bv_decide

private theorem notStray (p : Valid F) (s : val g ∈ stage F) : stray g ≠ true := by
  intro q
  obtain ⟨k,w⟩ := Bool.and_eq_true_iff.mp q
  have n : nib 7 (val g) ≠ 0 := by
    intro e
    exact bne_iff_ne.mp w (by
      unfold high
      simpa using MC.Cut.extract 7 (by decide) (val g) 0 (e.trans (nib0 7).symm))
  have loc : val g &&& stripe 7 = val g := (stageInfo p.fr).2.2.1 _ s 7 (by decide) n
  have ne := bne_iff_ne.mp (Bool.and_eq_true_iff.mp k).2
  have off : stripe 7 &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0 := by decide
  unfold ext at ne
  bv_decide

private theorem account (p : Valid F) (G : List Gate) :
    (G.filter live).length + (G.filter (fun g => feed g || stray g)).length ≤
      (G.filter (claim F)).length + (G.filter (Joint.used (stage F) 0)).length +
      (G.filter (Joint.used (stage F) 3)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have disj : live g → (feed g || stray g) ≠ true := by
      intro l q
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp l
      rcases Bool.or_eq_true_iff.mp q with u | u
      · simp [u] at b
      simp [stray,a] at u
    have inc : live g ∨ (feed g || stray g) →
        claim F g ∨ Joint.used (stage F) 0 g ∨ Joint.used (stage F) 3 g := by
      intro u
      have h : act (val g) ∨ stray g := by
        rcases u with l | q
        · exact .inl (Bool.and_eq_true_iff.mp l).1
        exact (Bool.or_eq_true_iff.mp q).imp_left (fun f => (Bool.and_eq_true_iff.mp f).1)
      by_cases t : val g ∈ stage F
      · have a := h.resolve_right (notStray p t)
        have e : val g &&& stripe 0 ≠ 0 ∨ val g &&& stripe 3 ≠ 0 := by
          unfold act at a
          bv_decide
        right
        exact e.imp
          (fun k => Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr t,bne_iff_ne.mpr k⟩)
          (fun k => Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr t,bne_iff_ne.mpr k⟩)
      exact .inl (Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr h,by simpa using t⟩)
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem chargeSharp (p : Valid F) (h : affected F ⊆ [0,3]) :
    44 + Bundle.Stage.spare (plan F) 1 + Bundle.Stage.spare (plan F) 4 +
      (F.filter live).length + (F.filter (fun g => feed g || stray g)).length ≤ F.length := by
  have s : [2,5,6,7] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have u := Physical.separate p s (by decide) c (claim F) (fun _ m q => exclude p c m q)
  have r := planSize F [2,5,6,7]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at u r
  have w := Bundle.Stage.clean2567 (validPlan p)
  change 44 + Joint.paid F 0 + Joint.paid F 3 + _ + _ ≤ kept F + _ + _ + _ + _ at w
  unfold Joint.paid at w
  have := account p F
  omega

theorem charge (p : Valid F) (h : affected F ⊆ [0,3]) :
    44 + (F.filter live).length + (F.filter (fun g => feed g || stray g)).length ≤ F.length := by
  have := chargeSharp p h
  omega

end MC.Cut.Strip.Fold.Triad.Triple
