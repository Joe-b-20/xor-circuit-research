import FourClaims
import HighAlone
import SinglePairBill

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask} {g : Gate}

private theorem allCodes (p : Valid F) (d : (direct F).length = 0)
    (u : (Exterior.captured F shortRows).length = 0) :
    ∀ t ∈ goal, provided F (codes F) t := by
  intro t hm
  rw [←goals] at hm
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hm
  have e : ∃ g ∈ F, val g = x := by
    rcases List.mem_append.mp m with y|y
    · exact Fifth.hasGate p y
    exact Six.hasGate p y
  obtain ⟨g,j,rfl⟩ := e
  have q : ¬(Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) := by
    intro n
    have h : val g ∈ Exterior.captured F shortRows :=
      List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr (Exterior.touch p.ok j n)⟩
    have := List.length_pos_of_mem h
    omega
  obtain ⟨a,b⟩ := Flow.parents p j
  obtain ⟨l,r⟩ := stampEarly p.ok.1 p.fr j
  have ab : code (val g) = code g.1 ^^^ code g.2 := codeXor _ _
  rcases easyOr p a (Classical.byContradiction (not_or.mp q).1) with v|⟨v,_⟩ <;>
    rcases easyOr p b (Classical.byContradiction (not_or.mp q).2) with w|⟨w,_⟩
  · have k : val g ∈ direct F := directEasy p m j v w
    have := List.length_pos_of_mem k
    omega
  · exact .inl ⟨_,w,_,m,rfl,_,v,l,by rw [ab];bv_decide⟩
  · exact .inl ⟨_,v,_,m,rfl,_,w,r,by rw [ab];bv_decide⟩
  exact .inr ⟨_,v,_,w,ab⟩

private theorem nzCodes (F : List Gate) : ∀ x ∈ codes F, x ≠ 0 := by
  intro x m
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
  have h := (List.mem_filter.mp k).2
  simp only [outside,Bool.and_eq_true,bne_iff_ne] at h
  have w := h.1.1.2
  unfold code nib;unfold stripe at w;bv_decide

private theorem stageQuiet (p : Valid F) (m : g ∈ F) (s : val g ∈ stage F)
    (q : Triple.quiet (val g)) (n : val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0) :
    Triple.quiet g.1 ∧ Triple.quiet g.2 := by
  obtain ⟨l,r⟩ := (stageInfo p.fr).2.2.2.1 _ m s
  let M := stripe 0 ||| stripe 3 ||| stripe 7
  have clean (x : Mask) (k : x ∈ stage F) : x &&& M = 0 ∨ x &&& M = x := by
    by_cases a : x = 0
    · simp [a]
    obtain ⟨j,b,t⟩ := Lens.someLane a
    have w := (stageInfo p.fr).2.2.1 _ k _ b t
    have z : stripe j &&& M = 0 ∨ stripe j &&& M = stripe j :=
      (show ∀ i ∈ positions, stripe i &&& M = 0 ∨ stripe i &&& M = stripe i by decide) j b
    unfold localTo at w
    bv_decide
  have u := clean _ l
  have v := clean _ r
  unfold M at u v
  simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
    bne_eq_false_iff_eq,beq_iff_eq,val] at q n ⊢
  bv_decide

theorem closedHigh (p : Valid F) (clear : ZeroStage F)
    (d : (direct F).length = 0) (u : (Exterior.captured F shortRows).length = 0)
    (c : (F.filter (outside F)).length = 4)
    (vanish : ∀ g ∈ F, Triple.quiet (val g) → (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) →
      sig (code (val g)) = 0) :
    ∀ g ∈ F, val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 → Triple.quiet (val g) →
      Triple.quiet g.1 ∧ Triple.quiet g.2 := by
  have count : (codes F).length = 4 := by rw [codes,List.length_map,c]
  intro g m v q
  by_cases s : val g ∈ stage F
  · exact stageQuiet p m s q v
  apply Classical.byContradiction
  intro b
  have k : Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true := by grind
  have y : val g ∉ shortRows := by
    intro h
    have j : val g ∈ Exterior.captured F shortRows := List.mem_filter.mpr
      ⟨h,List.contains_iff_mem.mpr (Exterior.touch p.ok m k)⟩
    have := List.length_pos_of_mem j;omega
  have t : g ∈ F.filter (outside F) := List.mem_filter.mpr ⟨m,by simp [outside,q,s,y]; exact v⟩
  have z : code (val g) ∈ codes F := List.mem_map_of_mem t
  exact noZeroSig p clear count (nzCodes F) (allCodes p d u) z (vanish g m q k)

/-- If the high part is closed, the 22 gates required on stripes 4,5,6
    are separate from the visible gates and the pure stripe-2 work. -/
theorem separateBound (p : Valid F)
    (b : 22 ≤ (F.filter (fun g => Triple.quiet (val g) &&
      (val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0))).length) :
    26 + Exterior.visible F + (F.filter pure2).length ≤ F.length := by
  let H := fun g => Triple.quiet (val g) && (val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0)
  change 22 ≤ (F.filter H).length at b
  have k := twoRows p
  have w (L : List Gate) :
      (L.filter H).length + Exterior.visible L + (L.filter twoSet).length ≤ L.length := by
    unfold Exterior.visible
    induction L with
    | nil => simp
    | cons g L ih =>
      have h : H g → Triple.quiet (val g) := fun m => (Bool.and_eq_true_iff.mp m).1
      have j : twoSet g → Triple.quiet (val g) ∧ ¬H g := by
        intro m
        obtain ⟨q,t⟩ := Bool.and_eq_true_iff.mp m
        refine ⟨(Bool.and_eq_true_iff.mp q).1,?_⟩
        intro v
        have u : seeAt 2 (val g) = val g := beq_iff_eq.mp t
        have f := bne_iff_ne.mp (Bool.and_eq_true_iff.mp v).2
        have e : Lens.window 2 &&& (stripe 4 ||| stripe 5 ||| stripe 6) = 0 := by decide
        unfold seeAt at u
        bv_decide
      simp only [List.filter_cons]
      grind only [List.length_cons,Bool.not_eq_true']
  have := w F
  omega

theorem separateHigh (p : Valid F)
    (a : ∀ g ∈ F, val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 → Triple.quiet (val g) →
      Triple.quiet g.1 ∧ Triple.quiet g.2) :
    26 + Exterior.visible F + (F.filter pure2).length ≤ F.length := by
  exact separateBound p (highAlone p a)
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
