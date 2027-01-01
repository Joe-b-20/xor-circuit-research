import SpanSeven
import JointSpan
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
open TwoHoles (out46A support46 sumsContains skipped)
open MC.Innovations (sums)
variable {G : List Gate}

def span7 (G F : List Gate) (T : List (Nib × Mask)) :=
  (labels G).map out46A ⊆
    sums ((T.map Prod.snd ++ labels F ++ skipped G).map out46A)

theorem spanInitial7 (G : List Gate) (T : List (Nib × Mask)) : span7 G G T := by
  intro x m
  rw [List.map_append,List.map_append]
  exact sumsContains (List.mem_append_left _ (List.mem_append_right _ m))

theorem spanStart7 (G : List Gate) : span7 G G startQ := spanInitial7 G _

theorem spanEnd7 (h : span7 G [] T) :
    (labels G).map out46A ⊆ sums ((T.map Prod.snd ++ skipped G).map out46A) := by
  simpa only [span7,labels,List.filter_nil,List.map_nil,List.append_nil] using h

theorem spanEnter7 (m : g ∈ G) (j : incoming g) (h : span7 G (g::F) T)
    (W : List (Nib × Mask)) : span7 G F (joinQ g T W) := by
  have e : labels (g::F) = edge g :: labels F := by
    rw [labels,List.filter_cons,if_pos j,List.map_cons];rfl
  unfold span7 at *
  rw [e] at h
  refine List.Subset.trans h (Innovations.included ?_)
  intro x u
  obtain ⟨y,k,rfl⟩ := List.mem_map.mp u
  apply sumsContains
  apply List.mem_map_of_mem
  rw [joinQ]
  by_cases a : allExt g
  · rw [if_pos a,List.map_cons]
    simp only [List.mem_append,List.mem_cons] at k ⊢
    grind only
  rw [if_neg a]
  have old : edge g ∈ skipped G := List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [j,a]⟩)
  simp only [List.mem_append,List.mem_cons] at k ⊢
  grind only

theorem spanSkip7 (j : ¬incoming g) (h : span7 G (g::F) T) : span7 G F T := by
  have e : labels (g::F) = labels F := by rw [labels,List.filter_cons,if_neg j];rfl
  unfold span7 at h
  rwa [e] at h

private theorem spanSwap7 (h : span7 G F T) (g : Gate) (R : List (Nib × Mask))
    (k : rest (val g) T ⊆ R)
    (v : out46A (val g) ∈ sums ((R.map Prod.snd ++ labels F ++ skipped G).map out46A)) :
    span7 G F R := by
  refine List.Subset.trans h (Innovations.included ?_)
  intro x m
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
  rw [List.append_assoc] at j
  rcases List.mem_append.mp j with u|u
  · obtain ⟨a,i,rfl⟩ := List.mem_map.mp u
    by_cases e : a.2 = val g
    · rw [e];exact v
    rw [List.append_assoc]
    exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
      (k (List.mem_filter.mpr ⟨i,bne_iff_ne.mpr e⟩)))))
  rw [List.append_assoc]
  exact sumsContains (List.mem_map_of_mem (List.mem_append_right _ u))

theorem spanPull7 (g : Gate) (h : span7 G F T) : span7 G F (pull g T) := by
  refine spanSwap7 h g _ (fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)) ?_
  rw [val,TwoHoles.out46Add,List.append_assoc]
  apply Innovations.add
  · exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
      (show (hit (val g) T,g.1) ∈ pull g T from List.mem_cons_self))))
  exact sumsContains (List.mem_map_of_mem (List.mem_append_left _ (List.mem_map_of_mem
    (show (hit (val g) T,g.2) ∈ pull g T from List.mem_cons_of_mem _ List.mem_cons_self))))

theorem spanLift7 (wf : wellFormed (g::F)) (a : ¬quiet g.1) (b : ¬quiet g.2)
    (h : span7 G F T) : span7 G F (rest (val g) T) := by
  refine spanSwap7 h g _ (List.Subset.refl _) ?_
  obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
  rw [val,TwoHoles.out46Add]
  have v := Innovations.add (support46 w l a) (support46 w r b)
  rw [List.map_append,List.map_append]
  exact Innovations.included (fun _ m => sumsContains
    (List.mem_append_left _ (List.mem_append_right _ m))) v
end MC.Cut.Strip.Fold.Triad.Exterior
