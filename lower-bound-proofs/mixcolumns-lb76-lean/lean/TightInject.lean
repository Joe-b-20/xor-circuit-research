import RankPressure
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

theorem rankInj {L : Word} (h : (rankRows (L.map code)).length = L.length)
    (a : x ∈ L) (b : y ∈ L) (e : code x = code y) : x = y := by
  apply Classical.byContradiction;intro n
  have sub : maskSpan (L.map code) ⊆ maskSpan ((L.erase x).map code) := by
    apply MC.Innovations.included
    intro t m
    obtain ⟨r,q,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp q
    apply liftMem;left
    by_cases j : w = x
    · rw [j,e]; exact List.mem_map_of_mem ((List.mem_erase_of_ne (Ne.symm n)).mpr b)
    exact List.mem_map_of_mem ((List.mem_erase_of_ne j).mpr k)
  have t : rankRows (L.map code) ⊆ rankRows ((L.erase x).map code) := by
    intro z f
    obtain ⟨w,k⟩ := List.mem_filter.mp f
    exact List.mem_filter.mpr ⟨w,List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp k))⟩
  have d : (rankRows (L.map code)).Nodup := (show goal.Nodup by decide).filter _
  have l := Nat.le_trans (subLen d t) (rankBound _)
  rw [List.length_map,List.length_erase_of_mem a,h] at l
  have := List.length_pos_of_mem a
  omega

theorem wireIs (u : x ∈ noiseWires F) : Triple.quiet x ∧ noise x ∧ code x ≠ 0 := by
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp u
  obtain ⟨w,h⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
  obtain ⟨⟨⟨q,k⟩,_⟩,_⟩ := (show ((Triple.quiet (val g) = true ∧
      val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0) ∧
      ¬val g ∈ stage F) ∧ ¬val g ∈ shortRows by
        simp only [outside,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
          ←Bool.not_eq_true,List.contains_iff_mem] at w;exact w)
  refine ⟨q,h,?_⟩
  unfold code nib;unfold stripe at k;bv_decide

theorem isWire (p : Valid F) (a : x ∈ wires F) (q : Triple.quiet x)
    (h : noise x) (z : code x ≠ 0) : x ∈ noiseWires F := by
  have n : x ∉ stage F := fun s => z (noiseZero p s h)
  have r : x ∉ shortRows := fun s => (show noise x ≠ false by simp [h])
    (beq_iff_eq.mp (List.all_eq_true.mp (show shortRows.all fun a => noise a == false
      by native_decide) _ s))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro j; apply z; unfold code nib; unfold stripe at j; bv_decide
  rcases List.mem_append.mp a with t|t
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp t
    have o : outside F g := by simp [outside,q,n,r];exact u
    have d : g ∈ F.filter (mixed F) := List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨o,h⟩⟩
    exact List.mem_map_of_mem d
  exact (n ((stageInfo p.fr).1 t)).elim

theorem other (a : x = g.1 ∨ x = g.2) : val g ^^^ x = g.1 ∨ val g ^^^ x = g.2 := by
  unfold val;bv_decide

theorem early (p : Valid F) (j : g ∈ F) (a : x = g.1 ∨ x = g.2) :
    stamp F x < stamp F (val g) := by
  have e := stampEarly p.ok.1 p.fr j
  rcases a with rfl|rfl
  · exact e.1
  exact e.2

theorem lowProjection (p : Valid F) (j : g ∈ F) (m : val g ∈ primary (col 2))
    (r : (rankRows (noisyCodes F)).length = (noisyCodes F).length)
    (u : x ∈ noiseWires F) (a : x = g.1 ∨ x = g.2) : seeAt 2 x = val g := by
  have z := of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all
    (fun t => decide (seeAt 2 t = t ∧ code t = 0 ∧ Triple.quiet t ∧ t ≠ 0))
      by native_decide) _ m)
  obtain ⟨k,v,d,n⟩ := z
  obtain ⟨q,_,nz⟩ := wireIs u
  have b : val g ^^^ x ∈ wires F := by
    obtain ⟨l,t⟩ := Flow.parents p j
    rcases other a with e|e <;> rw [e] <;> assumption
  have w : Triple.quiet (val g ^^^ x) := by
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,beq_iff_eq] at q d ⊢;bv_decide
  have eq : code (val g ^^^ x) = code x := by rw [codeXor,v];bv_decide
  have nn : ¬noise (val g ^^^ x) := by
    intro t
    have e := isWire p b w t (by rwa [eq])
    have H : (rankRows ((noiseWires F).map code)).length = (noiseWires F).length :=
      by rwa [wireLen,wireCode]
    have l := rankInj H e u eq
    exact n (by bv_decide)
  unfold seeAt at k ⊢
  rw [show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at k ⊢
  unfold noise at nn;bv_decide
