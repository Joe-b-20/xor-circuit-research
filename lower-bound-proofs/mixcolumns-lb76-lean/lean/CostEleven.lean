import RowBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

theorem directEasy (p : Valid F) (m : val g ∈ shortRows) (j : g ∈ F)
    (a : easy F g.1) (b : easy F g.2) : val g ∈ directRows F := by
  have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
  have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
  have s := stampEarly p.ok.1 p.fr j
  have t : g.1 ≠ val g := fun e => Nat.lt_irrefl _ (show stamp F g.1 < stamp F g.1 from
    Nat.lt_of_lt_of_le s.1 (Nat.le_of_eq (congrArg (stamp F) e.symm)))
  have u : g.2 ≠ val g := fun e => Nat.lt_irrefl _ (show stamp F g.2 < stamp F g.2 from
    Nat.lt_of_lt_of_le s.2 (Nat.le_of_eq (congrArg (stamp F) e.symm)))
  exact List.mem_filter.mpr ⟨m,List.any_eq_true.mpr ⟨g.1,easyStage p m t u a b l,
    List.contains_iff_mem.mpr (by rw [show val g ^^^ g.1 = g.2 by unfold val;bv_decide]
                                  exact easyStage p m u t b a r)⟩⟩

theorem intoSeries (p : Valid F) (m : val g ∈ shortRows) (j : g ∈ F)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2) :
    val g ∈ directRows F ∨ code (val g) ∈ series (codes F) := by
  have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
  have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
  have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
  obtain ⟨d,e⟩ := Flow.parents p j
  rcases easyOr p d a with k|⟨k,n⟩ <;> rcases easyOr p e b with w|⟨w,h⟩
  · exact .inl (directEasy p m j k w)
  · exact .inr (hitSeries w h u (by rw [r];exact easyAvail p k))
  · exact .inr (hitSeries k n u (by rw [l];exact easyAvail p w))
  right;unfold val at *;rw [codeXor] at u ⊢
  exact pairSeries k w u

theorem countOfCover (p : Valid F) (L : List Code) (h : ∀ g ∈ F, val g ∈ shortRows →
    Triple.quiet g.1 → Triple.quiet g.2 → val g ∈ directRows F ∨ code (val g) ∈ L) :
    8 ≤ (Exterior.captured F shortRows).length + (directRows F).length + L.length := by
  have sub : goal ⊆ (Exterior.captured F shortRows).map code ++ (directRows F).map code ++ L := by
    intro x a
    rw [←goals] at a
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp a
    have gate : ∃ g ∈ F, val g = v := by
      rcases List.mem_append.mp m with r|r
      · exact Fifth.hasGate p r
      exact Six.hasGate p r
    obtain ⟨g,j,rfl⟩ := gate
    simp only [List.mem_append]
    by_cases y : Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true
    · have mem : val g ∈ Exterior.captured F shortRows :=
        List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr (Exterior.touch p.ok j y)⟩
      exact .inl (.inl (List.mem_map_of_mem mem))
    rcases h g j m (Classical.byContradiction (fun a => y (.inl a)))
      (Classical.byContradiction (fun a => y (.inr a))) with z|z
    · exact .inl (.inr (List.mem_map_of_mem z))
    exact .inr z
  have t := subLen (show goal.Nodup by decide) sub
  rwa [show goal.length = 8 by decide,List.length_append,List.length_append,List.length_map,
      List.length_map] at t

theorem shortEleven (p : Valid F)
    (q : 7 + (directRows F).length ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6) :
    11 ≤ Joint.paid F 4 + Joint.paid F 5 + Joint.paid F 6 +
      (F.filter (outside F)).length + shortCost (Exterior.captured F shortRows).length := by
  have h := countOfCover p (series (codes F)) (fun _ j m => intoSeries p m j)
  have t := bound (codes F)
  have e : (codes F).length = (F.filter (outside F)).length := List.length_map _
  rw [e] at t
  unfold shortCost
  split at t <;> repeat' first | omega | split
