import JointLedger
import JointEquality
import AllParity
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
variable {G : List Gate}

/-- Two actual roots with identical projection disagree on one of the
eight inputs of the cancellation problem. -/
def disagreement (F : List Gate) :=
  ∃ x, link (base F) x ∧ x &&& in12 ≠ 0

theorem plainReps (R : Word) : ∃ P : Word, P ⊆ R ∧ (P.map key).Nodup ∧ R.map key ⊆ P.map key := by
  induction R with
  | nil => exact ⟨[],List.Subset.refl _,by simp,List.Subset.refl _⟩
  | cons x xs ih =>
    obtain ⟨P,m,n,k⟩ := ih
    by_cases h : key x ∈ P.map key
    · exact ⟨P,List.subset_cons_of_subset _ m,n,List.cons_subset.mpr ⟨h,k⟩⟩
    exact ⟨x::P,List.cons_subset.mpr ⟨List.mem_cons_self,List.subset_cons_of_subset _ m⟩,
      List.nodup_cons.mpr ⟨h,n⟩,List.cons_subset.mpr ⟨List.mem_cons_self,List.subset_cons_of_subset _ k⟩⟩

theorem stableOf (no : ¬disagreement F) : stable F := by
  obtain ⟨P,h,n,k⟩ := plainReps (base F)
  refine ⟨P,?_,n⟩
  intro x m
  obtain ⟨y,u,q⟩ := List.mem_map.mp (k (List.mem_map_of_mem m))
  exact ⟨y,u,q.symm,Classical.byContradiction fun b => no ⟨_,⟨x,m,y,h u,q.symm,rfl⟩,b⟩⟩

theorem stableSub (s : G.Sublist F) (a : stable F) : stable G := by
  obtain ⟨P,j,k⟩ := a
  have sub : (base G).Sublist (base F) :=
    List.Sublist.append ((s.filter charged).map val) (List.Sublist.refl _)
  exact ⟨P,fun x m => j x (sub.subset m),k⟩

theorem stableZero (n : effective F = 0) : stable F :=
  ⟨collapse (base F),coverage,excess_zero.mp n⟩

theorem initialWork (p : Valid F) : Work F F startQ [] [] := by
  refine ⟨pendingStart _,readyStart p,fun _ m => (List.not_mem_nil m).elim,fun _ => rfl,rfl,
    spanStart _,spanStart7 _,startAlign,?_,fun _ m => (List.not_mem_nil m).elim⟩
  intro a m
  simp only [startQ,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> left <;> decide

/-- Quiet auxiliaries may themselves be arbitrary cancellations. Even then
the four output requests require both counts if roots have no discrepancy. -/
theorem jointBoth (p : Valid F) (z : stable F) (n : 2 ≤ (exits2 F).length) :
    15 ≤ (F.filter allExt).length + (F.filter aux2).length ∧
    18 ≤ (F.filter Seventh.incoming).length + (F.filter aux2).length := by
  obtain ⟨a,b⟩ := stepLedger p z (List.Sublist.refl _) p.ok.1 p.fr (initialWork p)
  simp only [List.length_nil,show startQ.length = 4 by rfl,funds] at a b
  have := rowBound p
  omega

theorem crossing (ok : Computes F)
    (low : (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 17) :
    disagreement F ∧ 1 ≤ effective F := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have p : Valid G := ⟨h,c⟩
  have l := (s.filter Seventh.incoming).length_le
  have a := (s.filter aux2).length_le
  have e := twoExits p (smallAux p (by omega))
  have no : ¬stable F := by
    intro v
    have := (jointBoth p (stableSub s v) e).2
    omega
  exact ⟨Classical.byContradiction (fun b => no (stableOf b)),
    Nat.le_of_not_gt (fun t => no (stableZero (by omega)))⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
