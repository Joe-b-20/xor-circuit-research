import ShiftStar
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

/-- If a target uses any outside bit, some nonstage ancestor does too. -/
theorem findForeign (p : Valid F) (w : Window B M) (d : reaches F B x)
    (z : x &&& M ≠ x) :
    ∃ y, reaches F B y ∧ y ∉ stage F ∧ y &&& M ≠ y := by
  apply Classical.byContradiction;intro no
  have pair (y) (r : reaches F B y) : y &&& M = 0 ∨ y &&& M = y := by
    by_cases h : y ∈ stage F
    · exact stageProject p w (List.mem_cons_of_mem _ h)
    exact .inr (Classical.byContradiction (fun u => no ⟨y,r,h,u⟩))
  obtain ⟨i,r,b,f,t,l⟩ := d
  have run (u) (m : Leads F x u) (a1 : path F i u) (e : u &&& M = u) : x &&& M = x := by
    induction m with
    | here => exact e
    | @via y g s m a ih =>
      apply ih (Routes.pathParent m a a1)
      have k := follow m (show reaches F B (val g) from ⟨i,r,b,a1⟩)
      have l := pair _ k.1
      have h := pair _ k.2
      have ne : val g ≠ 0 := by
        intro eq
        obtain ⟨k,t,d⟩ := a1
        have nz := (show ∀ i ∈ positions, (0:Mask) ∉ primary (col i) by native_decide) i r
        obtain ⟨j,c,v,_⟩ := Lens.childPath d (fun e => nz (by rwa [←eq,e]))
        obtain ⟨x1,x2⟩ := inputsNonzero p.ok.1 p.fr c
        exact v.elim (fun y => x1 (y.symm.trans eq)) (fun y => x2 (y.symm.trans eq))
      unfold val at ne e
      rcases a with rfl|rfl <;> bv_decide
  exact z (run f l ⟨f,t,.here⟩ (w.outputs f ⟨i,r,b,t⟩))

theorem singleWindow (w : Window B M) (b : B r) : Window (singleBlock r) M :=
  ⟨w.stripes,fun x h => by
    obtain ⟨i,m,t,u⟩ := h
    exact w.outputs x ⟨i,m,by rw [show block i = r from beq_iff_eq.mp t];exact b,u⟩⟩

theorem internalCross (b : B r) (m : g ∈ carriers F (singleBlock r) M)
    (d : g ∈ remnant F B) : across F B (singleBlock r) g := by
  obtain ⟨_,c,_⟩ := mx m
  have out : ¬reaches F (complement B) (val g) := by
    intro k
    have u : wanted F (complement B) g := decide_eq_true (.inr k)
    have i := (List.mem_filter.mp d).2
    change (!wanted F (complement B) g) = true at i
    simp [u] at i
  obtain ⟨n,⟨i,q,e,s⟩,⟨j,w,u,t⟩⟩ := acrossIff.mp c
  have bj : B (block j) := by
    apply Classical.byContradiction;intro no
    exact out ⟨j,w,by simp [complement,no],t⟩
  have imp (l) (m : l ∈ positions) (p : path F l (val g)) (D : Nat → Bool)
      (h : D (block l)) : (usesAt F g).any (fun k => D (block k)) := by
    have o : sees F (block l) g := decide_eq_true ⟨n,l,m,by simp,p⟩
    obtain ⟨k,mk,s⟩ := seenPlace.mp o
    exact List.any_eq_true.mpr ⟨k,mk,by rw [s];exact h⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨imp i q s (side B (singleBlock r)) (Bool.and_eq_true_iff.mpr
      ⟨by rw [show block i = r from beq_iff_eq.mp e];exact b,e⟩),
    imp j w t (side B (complement (singleBlock r))) (Bool.and_eq_true_iff.mpr ⟨bj,u⟩)⟩

theorem Star.internal (S : Star F B M a) (p : Timely F) (w : Window B M) :
    ∃ r ∈ blocks, B r ∧ ¬reaches F (singleBlock r) (val a &&& M) ∧
      3 ≤ (carriers F (singleBlock r) M).length ∧
      carriers F (singleBlock r) M ⊆ remnant F B := by
  obtain ⟨_,_,r,t,b,d,n⟩ := S.missesRoot p w
  have k := (mx S.root).2.2.2
  obtain ⟨x,h,s,z⟩ := findForeign p.valid (singleWindow w b) d (by unfold ext at *;bv_decide)
  have g := Trim.toReduced p
  have sp : ShortPatterns F := ⟨g.noTriangle,g.noUndo⟩
  refine ⟨r,t,b,n,threeMixed p.toLeast sp (singleWindow w b) h s z,?_⟩
  intro j m
  obtain ⟨u,c,l,f⟩ := mx m
  obtain ⟨v,y,_⟩ := acrossIff.mp c
  have no : ¬reaches F (complement B) (val j) := by
    intro q
    have m1 : j ∈ carriers F B M := mix u (acrossIff.mpr ⟨v,selected b y,q⟩) l
      (fun e => f (by unfold ext;bv_decide))
    have ra : reaches F (singleBlock r) (val a) := by
      by_cases e : j = a
      · subst j;exact y
      rcases S.rays j m1 e with i|i <;> rw [i]
      · exact (follow u y).1
      exact (follow u y).2
    have k := follow (mx S.root).1 ra
    exact n ((S.rootGate p.valid w).left.elim (fun e => e.symm ▸ k.1) (fun e => e.symm ▸ k.2))
  exact List.mem_filter.mpr ⟨u,by
    change (!decide (val j ∈ stage F ∨ reaches F (complement B) (val j))) = true
    simp [v,no]⟩

theorem Star.overlap (S : Star F B M a) (p : Timely F) (w : Window B M) :
    ∃ r ∈ blocks, B r ∧ 3 ≤ (carriers F (singleBlock r) M).length ∧
      carriers F (singleBlock r) M ⊆ remnant F B ∧
      (carriers F B M).length + (carriers F (singleBlock r) M).length ≤ Routes.repeats F ∧
      (carriers F (singleBlock r) M).length ≤ forced F B := by
  obtain ⟨r,t,b,_,l,s⟩ := S.internal p w
  have i :(carriers F (singleBlock r) M).length ≤
      (F.filter (across F B (singleBlock r))).length := by
    apply subLen ((gatesND p.valid.fr).filter _)
    intro g m
    exact List.mem_filter.mpr ⟨(mx m).1,internalCross b m (s m)⟩
  have j : (carriers F B M).length ≤ bridges F B := by
    apply subLen ((gatesND p.valid.fr).filter _)
    intro g m
    exact List.mem_filter.mpr ⟨(mx m).1,(mx m).2.1⟩
  have q := splitAll p.toLeast B
  have u := crossCount p.valid B (singleBlock r)
  exact ⟨r,t,b,l,s,by omega,by omega⟩

#print axioms Star.overlap
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
