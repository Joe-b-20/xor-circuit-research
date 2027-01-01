import MergeRoles
import ResetSix
import VisibleAux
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
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section

theorem compareRepeats (F : List Gate) :
    effective F ≤ over F ∧ effective F ≤ resets F ∧ resets F ≤ effective F + (F.filter reset).length := by
  have inc (J R : Word) : (collapse R).Sublist (collapse (J++R)) := by
    induction J with
    | nil => exact List.Sublist.refl _
    | cons x J ih =>
      rw [List.cons_append,collapse];split
      · exact ih
      exact ih.cons _
  have h := resetExtra ((F.filter reset).map val) (base F)
  rw [List.length_map] at h
  exact ⟨excessSub (collapse_smaller _),excessSub (inc _ _),h⟩

def filled (F : List Gate) :=
  F.length ≤ 62 + resets F + full F + (F.filter extEntry).length

def singleCondition (R : Word) (n : Nat) :=
  ∃ (x : Mask) (r : Nib) (U : List Nib), link R x ∧ r ∈ U ∧ Reach [] U ∧
    Palette.Spare.permitted r (nib 2 x) (weight x 1) (weight x 2) ∧
    (n ≤ 0 → tightRole x r U)

structure Rigid (F : List Gate) : Prop where
  real : 1 ≤ effective F
  cost : over F + (F.filter incoming).length + (F.filter aux2).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ 17
  seven : 7 ≤ (F.filter Seventh.highOnly).length
  parity : ∀ x ∈ wires F, Triple.act x → TwoGap.Shear.odd x = false
  realRole : effective F = 1 → singleCondition (base F)
      ((F.filter incoming).length + (F.filter aux2).length - 15)
  exactCounts : (TwoHoles.spare F).length = 0 →
    effective F = over F ∧ resets F = over F + (F.filter reset).length ∧
    (F.filter incoming).length = (F.filter extEntry).length + (F.filter reset).length + 3 ∧
    (F.filter charged).length = over F + 33

theorem rigid76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7])
    (sp : quietAux F) (sat : filled F) : Rigid F := by
  obtain ⟨a,b,c⟩ := resetParity p cl sat
  have t := visibleAux p cl
  have v := Seventh.counts F
  rw [split_charge] at a
  have cost : over F + (F.filter incoming).length + (F.filter aux2).length +
      (if Joint.paid F 4 = 0 then 0 else 1) ≤ 17 := by omega
  obtain ⟨q1,q2,q3⟩ := compareRepeats F
  have cap := (cap76 p cl l).1
  have y := auxBound p cl
  have out := quietExitsAux p sp (by omega)
  have real : 1 ≤ effective F := by
    obtain ⟨D,j,_,price⟩ := originalPrice p sp out
    apply Nat.le_of_not_gt;intro zero
    rw [List.length_eq_zero_iff.mp (show D.length = 0 by omega),noChanges,List.length_nil] at price
    omega
  refine ⟨real,cost,b,c,?_,?_⟩
  · intro q
    obtain ⟨x,r,U,h,i,j,k,u⟩ := originalRole p sp out q (by omega)
    exact ⟨x,r,U,h,i,j,k,fun _ => u (by omega)⟩
  intro ns
  obtain ⟨r,j,k⟩ := resetExact p cl ns sat
  change resets F = _ at r
  exact ⟨by omega,r,j,k⟩

structure Corrected (F : List Gate) : Prop where
  allFour : primary (col 2) ⊆ (exits2 F).map val
  positive : 1 ≤ resets F
  budget : resets F + full F + ((F.filter extEntry).length - 12) ≤ 2
  minimum : 12 ≤ (F.filter extEntry).length
  displacement : ∃ D : List (Nib × Mask), D.length = resets F ∧ (∀ a ∈ D, link (resetRoots F) a.2) ∧
      1 + resets F + (full F - (F.filter aux2).length) ≤ (changes D).length
  one : resets F = 1 → singleCondition (resetRoots F)
    ((F.filter extEntry).length + (F.filter aux2).length - 12)
  edge : filled F → Rigid F
  slack : ¬filled F → resets F = 1 ∧ full F = 0 ∧
    (F.filter extEntry).length = 12 ∧ (F.filter aux2).length = 0

theorem corrected76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7])
    (sp : quietAux F) : Corrected F := by
  obtain ⟨a,b,c,d⟩ := repeated76 p l cl sp
  have h := auxBound p cl
  have out := quietExitsAux p sp (by omega)
  refine ⟨out,a,b,c,d,?_,rigid76 p l cl sp,?_⟩
  · intro n
    obtain ⟨x,r,U,g,i,j,k,u⟩ := resetRole p sp out n (by omega)
    exact ⟨x,r,U,g,i,j,k,fun _ => u (by omega)⟩
  unfold filled
  intro z
  omega

def extraExit (F : List Gate) := ∃ g ∈ TwoHoles.spare F, aux2 g ∧
  key g.1 = key g.2 ∧ key g.1 ≠ 0

theorem specialExit (p : Valid F) (cl : Clean F [5,6,7]) (bad : ¬quietAux F) : extraExit F := by
  apply Classical.byContradiction
  intro no
  apply bad
  intro g m
  obtain ⟨k,b⟩ := List.mem_filter.mp m
  have q := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1
  rw [keyZero,val,keyAdd] at q
  have e : key g.1 = key g.2 := by bv_decide
  rw [keyZero,keyZero,←e]
  rcases auxType p cl k b with ⟨a,_⟩|h
  · have n := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2
    obtain ⟨u,_,t,_⟩ := hotParents p k a n
    have d := localHot p u t
    unfold key stripe
    unfold in12 stripe at d
    bv_decide
  have z : key g.1 = 0 := Classical.byContradiction (fun v => no ⟨_,h,b,e,v⟩)
  exact ⟨z,z⟩

theorem alternate76 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    (extraExit F ∧ 1 ≤ (F.filter aux2).length ∧ 1 ≤ full F ∧
      resets F + full F + ((F.filter extEntry).length - 12) ≤ 2) ∨ Corrected F := by
  by_cases sp : quietAux F
  · exact .inr (corrected76 p l cl sp)
  have t := specialExit p cl sp
  obtain ⟨g,m,b,_⟩ := t
  have a : 1 ≤ (F.filter aux2).length := List.length_pos_of_mem
    (List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,b⟩)
  have := auxBound p cl
  exact .inl ⟨specialExit p cl sp,a,by omega,(cap76 p cl l).1⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
