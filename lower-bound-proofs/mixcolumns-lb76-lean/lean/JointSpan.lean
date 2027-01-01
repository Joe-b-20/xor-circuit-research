import SpanFour
import JointRead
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
open TwoHoles (out4 out4Add support4 sumsContains)
open MC.Innovations (sums)
variable {G : List Gate}

def spanQ (G F : List Gate) (T : List (Nib × Mask)) :=
  ((G.filter allExt).map edge).map out4 ⊆
    sums (((T.map Prod.snd) ++ ((F.filter allExt).map edge)).map out4)

theorem spanInitial (G : List Gate) (T : List (Nib × Mask)) : spanQ G G T := by
  intro x m
  rw [List.map_append]
  exact sumsContains (List.mem_append_right _ m)

theorem spanStart (G : List Gate) : spanQ G G startQ := spanInitial G _

theorem spanEnd (h : spanQ G [] T) :
    ((G.filter allExt).map edge).map out4 ⊆ sums ((T.map Prod.snd).map out4) := by
  simpa only [spanQ,List.filter_nil,List.map_nil,List.append_nil] using h

theorem spanEnter (j : incoming g) (h : spanQ G (g::F) T) (W : List (Nib × Mask)) :
    spanQ G F (joinQ g T W) := by
  unfold spanQ at *
  rw [List.filter_cons] at h
  rw [joinQ]
  by_cases n : Triple.ext (edge g) ≠ 0
  · have e : allExt g := Bool.and_eq_true_iff.mpr ⟨j,bne_iff_ne.mpr n⟩
    rw [if_pos e,List.map_cons] at h
    rw [if_pos e,List.map_cons,List.cons_append]
    refine List.Subset.trans h (Innovations.included ?_)
    intro x m
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    apply sumsContains
    apply List.mem_map_of_mem
    rcases List.mem_append.mp k with z|z
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ z)
    rcases List.mem_cons.mp z with rfl|z
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_right _ z)
  have e : ¬allExt g := fun m => n (bne_iff_ne.mp (Bool.and_eq_true_iff.mp m).2)
  rw [if_neg e] at h ⊢
  exact h

theorem spanSkip (j : ¬incoming g) (h : spanQ G (g::F) T) : spanQ G F T := by
  have z : ¬allExt g := fun h => j (Bool.and_eq_true_iff.mp h).1
  unfold spanQ at h
  rwa [List.filter_cons,if_neg z] at h

private theorem spanSwap (h : spanQ G F T) (g : Gate) (R : List (Nib × Mask))
    (k : rest (val g) T ⊆ R)
    (v : out4 (val g) ∈ sums ((R.map Prod.snd ++ (F.filter allExt).map edge).map out4)) :
    spanQ G F R := by
  refine List.Subset.trans h (Innovations.included ?_)
  intro x m
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp j with u|u
  · obtain ⟨a,i,rfl⟩ := List.mem_map.mp u
    by_cases e : a.2 = val g
    · rw [e];exact v
    exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
      (k (List.mem_filter.mpr ⟨i,bne_iff_ne.mpr e⟩)))))
  exact sumsContains (List.mem_map_of_mem (List.mem_append_right _ u))

theorem spanPull (g : Gate) (h : spanQ G F T) : spanQ G F (pull g T) := by
  refine spanSwap h g _ (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) ?_
  rw [val,out4Add]
  apply Innovations.add
  · exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
      (show (hit (val g) T,g.1) ∈ pull g T from List.mem_cons_self))))
  exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
    (show (hit (val g) T,g.2) ∈ pull g T from List.mem_cons_of_mem _ List.mem_cons_self))))

theorem spanLift (wf : wellFormed (g::F)) (a : ¬quiet g.1) (b : ¬quiet g.2)
    (h : spanQ G F T) : spanQ G F (rest (val g) T) := by
  refine spanSwap h g _ (List.Subset.refl _) ?_
  obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
  rw [val,out4Add]
  have v := Innovations.add (support4 w l a) (support4 w r b)
  rw [List.map_append]
  exact Innovations.included (fun _ m => sumsContains (List.mem_append_right _ m)) v
end MC.Cut.Strip.Fold.Triad.Exterior
