import ResetSix
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act ext)
open MC.Dual Physical TwoHoles Classical
noncomputable section

def allExt (g : Gate) := incoming g && ext (edge g) != 0
def highReset (g : Gate) := reset g && !act (val g)

theorem highResetSpare (p : Valid F) (cl : Clean F [5,6,7]) (m : g ∈ F) (r : reset g)
    (h : ¬act (val g)) : g ∈ TwoHoles.spare F := by
  have i := resetIncoming r
  have a := resetDry r
  have z : ¬quiet (val g) := by simpa using (Bool.and_eq_true_iff.mp i).1
  have hs : val g &&& stripe 7 ≠ 0 := by
    intro bad
    exact z (by simp [Triple.quiet,Triple.high,h,bad])
  have q : val g ∉ primary (col 2) := fun b =>
    z (List.all_eq_true.mp (by native_decide : (primary (col 2)).all quiet) _ b)
  have no : ¬Triple.stray g := by simp [Triple.stray,a]
  obtain ⟨e,v,_⟩ := edgeData i
  have hx : tail g &&& stripe 7 ≠ 0 := by
    unfold key at e
    bv_decide
  have tx : ext (tail g) ≠ 0 := by
    have b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp r).2
    rw [←v] at b
    unfold ext at a b ⊢
    bv_decide
  have t : tail g ∉ stage F := by
    intro b
    have eq := Six.localPure p b _ (by decide) hx
    unfold ext stripe at tx
    unfold stripe at eq
    bv_decide
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ⟨?_,h,no,q⟩⟩
  rintro (s|⟨j,u,y⟩)
  · obtain ⟨l,b⟩ := (stageInfo p.fr).2.2.2.1 g m s
    apply t
    unfold tail;split <;> assumption
  have sj : j ∈ positions := (by decide : [5,6,7] ⊆ positions) u
  have k : tail g ∈ wires F := by
    obtain ⟨l,w⟩ := Flow.parents p m
    unfold tail;split <;> assumption
  have d : usedAt F j (tail g) := by
    obtain ⟨l,w⟩ := p.closed _ m _ sj (Bool.and_eq_true_iff.mp y).1
    unfold tail;split <;> assumption
  have j' := Lens.withinBlock p sj (cl j u) k t d
  have tab : Lens.window j &&& stripe 7 = 0 ∨
      Lens.window j &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0 := by
    simp at u;rcases u with rfl|rfl|rfl <;> decide
  unfold Lens.seeAt at j'
  unfold ext at tx
  bv_decide

theorem allExtCount (F : List Gate) :
    (F.filter allExt).length = (F.filter extEntry).length + (F.filter reset).length := by
  induction F with
  | nil => rfl
  | cons g t ih =>
    have q : allExt g ↔ extEntry g ∨ reset g := by
      simp only [allExt,extEntry,reset,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      by_cases w : ext (val g) = 0 <;> simp only [w,ne_eq,not_true_eq_false,not_false_eq_true,and_false,and_true,false_and,or_false,false_or]
    have k : extEntry g → ¬reset g := fun h z =>
      bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).2 (resetDry z)
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem countHighReset (F : List Gate) :
    (F.filter reset).length =
      (((F.filter reset).map val).filter act).length + (F.filter highReset).length := by
  induction F with
  | nil => rfl
  | cons g t ih =>
    have h : highReset g ↔ reset g ∧ ¬act (val g) := by simp [highReset]
    rw [List.filter_cons,List.filter_cons]
    split <;> (try simp only [List.map_cons,List.filter_cons]) <;> grind only [List.length_cons]

theorem bankHighReset (p : Valid F) (cl : Clean F [5,6,7]) :
    (F.filter highReset).length + (F.filter aux2).length ≤ (TwoHoles.bank F).length := by
  let Y := fun g => highReset g || aux2 g
  have part (B : List Gate) : (B.filter highReset).length + (B.filter aux2).length =
      (B.filter Y).length := by
    induction B with
    | nil => rfl
    | cons g t ih =>
      have dis : highReset g → ¬aux2 g := by
        intro a b
        have k := resetIncoming (Bool.and_eq_true_iff.mp a).1
        have q := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1
        simp [incoming,q] at k
      have eq : Y g ↔ highReset g ∨ aux2 g := Bool.or_eq_true_iff
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  rw [part]
  unfold TwoHoles.bank; rw [List.length_map]
  apply subLen ((gatesND p.fr).filter _)
  intro g m
  obtain ⟨k,b⟩ := List.mem_filter.mp m
  rcases Bool.or_eq_true_iff.mp b with v|v
  · obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp v
    exact List.mem_append_right _ (highResetSpare p cl k i (by simpa using j))
  rcases auxType p cl k v with ⟨_,h|h⟩|h
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨k,h⟩))))
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨k,h⟩))))
  exact List.mem_append.mpr (.inr h)

/-- If every nonzero extension edge is kept, high resets can be paid for
by spare gates which are disjoint from the quiet auxiliary gates. -/
theorem allBudget (p : Valid F) (cl : Clean F [5,6,7]) :
    62 + excess (collapse (base F)) + (F.filter allExt).length + (F.filter aux2).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  have b := arbitraryClean p cl
  have u := resetFees F
  have w := collapseCost p
  have a := allExtCount F
  have r := countHighReset F
  have d := bankHighReset p cl
  unfold LastPressure.pressure at b
  unfold TwoHoles.fees at u
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
