import WindowPrices
import TwoTriangles
namespace MC.Cut.Strip.Fold.Triad.LocalWindows
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
open Exterior (over overPrice48)
open QuietRoutes (relevant side seven)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i : Nat} {g : Gate}

theorem localTwelve (p : Valid F) (b : i ∈ [2,5,6]) (z : i ∉ affected F) :
    12 ≤ (F.filter (here i)).length :=
  twelve p b (cleanCover p b z (fun _ m => Core.inputsNonzero p.ok.1 p.fr m))

theorem localTen (p : Valid F) (b : i ∈ [2,5,6]) (z : i ∉ branchBlocks F) :
    10 ≤ (F.filter (here i)).length := by
  by_cases m : i ∈ affected F
  · obtain ⟨d,k⟩ := QuietRoutes.uniqueByMask256 p i b m z (~~~(Lens.window i))
      (by bv_decide) (by simp at b;rcases b with rfl|rfl|rfl <;> native_decide)
    apply ten p b
    refine ⟨d,?_⟩
    rintro g u ⟨r,w,t⟩
    have l : seeAt i (val g) = val g := (of_decide_eq_true r).1
    obtain ⟨a,c⟩ := Core.inputsNonzero p.ok.1 p.fr u
    have n : seeAt i g.1 ≠ g.1 ∨ seeAt i g.2 ≠ g.2 := by
      apply Classical.byContradiction;intro h
      exact t ⟨⟨Classical.byContradiction (fun j => h (.inl j)),a⟩,
        ⟨Classical.byContradiction (fun j => h (.inr j)),c⟩⟩
    unfold seeAt at l n
    exact (k g u w (by bv_decide) (by bv_decide)).1
  exact Nat.le_trans (by decide) (localTwelve p b m)

/-- The price of the four classes is simultaneous. The last class may
use arbitrary other stripes, including bits from the first window. -/
theorem together (F : List Gate) (h : Bool) :
    Exterior.visible F + (F.filter (here 2)).length + (F.filter (here (QuietRoutes.clean h))).length +
    (F.filter (relevant h)).length ≤ F.length := by
  unfold Exterior.visible
  induction F with
  | nil => simp
  | cons g F ih =>
    have a : here 2 g → Triple.quiet (val g) ∧ ¬here (QuietRoutes.clean h) g ∧ ¬relevant h g := by
      intro m
      obtain ⟨e,n⟩ := of_decide_eq_true m
      have u : Lens.window 2 &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| Lens.window (QuietRoutes.clean h) |||
          stripe (QuietRoutes.side h)) = 0 := by cases h <;> decide
      unfold seeAt at e
      simp only [here,inside,decide_eq_true_eq,seeAt,relevant,Physical.active,Triple.quiet,
        Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq,bne_iff_ne]
      bv_decide
    have c : here (QuietRoutes.clean h) g → Triple.quiet (val g) ∧ ¬relevant h g := by
      intro m
      obtain ⟨e,n⟩ := of_decide_eq_true m
      have u : Lens.window (QuietRoutes.clean h) &&& (stripe 0 ||| stripe 3 ||| stripe 7 ||| stripe (QuietRoutes.side h)) = 0 :=
        by cases h <;> decide
      unfold seeAt at e
      simp only [relevant,Physical.active,Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,
        Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq,bne_iff_ne]
      bv_decide
    have d : relevant h g → Triple.quiet (val g) := fun k => (Bool.and_eq_true_iff.mp k).1
    simp only [List.filter_cons]
    grind only [List.length_cons,Bool.not_eq_true']

theorem price (p : Valid F) (h : Bool) :
    55 + over F + (F.filter (here 2)).length + (F.filter (here (QuietRoutes.clean h))).length +
      (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have := together F h
  have := QuietRoutes.seven h p
  have := (overPrice48 p.ok).2
  omega

theorem combined (p : Valid F) (i : Nat) (b : i ∈ [5,6]) :
    55 + over F + (F.filter (here 2)).length + (F.filter (here i)).length +
      (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  simp at b
  rcases b with rfl|rfl
  · exact price p true
  exact price p false

theorem pair77 (p : Valid F) (b : i ∈ [5,6])
    (x : 2 ∉ affected F ∧ i ∉ branchBlocks F ∨ 2 ∉ branchBlocks F ∧ i ∉ affected F) :
    77 + over F + (if (Exterior.boundary F).contains 4 then 1 else 0) ≤ F.length := by
  have t := combined p i b
  rcases x with ⟨u,v⟩|⟨u,v⟩
  · have := localTwelve p (by decide : 2 ∈ [2,5,6]) u
    have := localTen p (List.mem_cons_of_mem 2 b) v
    omega
  have := localTen p (by decide : 2 ∈ [2,5,6]) u
  have := localTwelve p (List.mem_cons_of_mem 2 b) v
  omega

/-- At the physical endpoint either 2 branches, both 5 and 6 branch,
    or the entire quiet triple is affected. -/
theorem forkOrThree (ok : Computes F) (l : F.length ≤ 76) :
    2 ∈ branchBlocks F ∨ (5 ∈ branchBlocks F ∧ 6 ∈ branchBlocks F) ∨ [2,5,6] ⊆ affected F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  by_cases u : 2 ∈ branchBlocks F
  · exact .inl u
  right
  have a (j : Nat) (h : j ∈ [5,6]) : j ∈ affected F := by
    apply Classical.byContradiction;intro n
    have := pair77 p h (.inr ⟨u,n⟩)
    omega
  by_cases v : 2 ∈ affected F
  · exact .inr (List.cons_subset.mpr ⟨v,fun {j} h => a j h⟩)
  have d (j : Nat) (h : j ∈ [5,6]) : j ∈ branchBlocks F := by
    apply Classical.byContradiction;intro n
    have := pair77 p h (.inl ⟨v,n⟩)
    omega
  exact .inl ⟨d 5 (by decide),d 6 (by decide)⟩

end
end MC.Cut.Strip.Fold.Triad.LocalWindows
