import OverCost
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
def shapeKey (x : Mask) := (key x,ext x)

/-- Keep one representative per visible key and restriction to stripes 1,2,4. -/
def collapse : Word → Word
  | [] => []
  | x::xs => if shapeKey x ∈ xs.map shapeKey then collapse xs else x :: collapse xs

theorem collapse_smaller (R : Word) : (collapse R).Sublist R := by
  induction R with
  | nil => exact List.Sublist.refl _
  | cons x t ih =>
    rw [collapse];split
    · exact ih.cons _
    exact ih.cons₂ _

theorem collapse_sub (R : Word) : collapse R ⊆ R := (collapse_smaller R).subset

theorem collapseND (R : Word) : ((collapse R).map shapeKey).Nodup := by
  induction R with
  | nil => simp [collapse]
  | cons x t ih =>
    rw [collapse];split
    · exact ih
    rename_i h
    exact List.nodup_cons.mpr ⟨fun m => h (((collapse_smaller t).map shapeKey).subset m),ih⟩

theorem coverageFull (x : Mask) (m : x ∈ R) :
    ∃ y ∈ collapse R, key x = key y ∧ ext x = ext y := by
  induction R generalizing x with
  | nil => simp at m
  | cons a t ih =>
    rw [collapse]
    split
    · rename_i h
      rcases List.mem_cons.mp m with rfl|k
      · obtain ⟨b,l,e⟩ := List.mem_map.mp h
        obtain ⟨y,j,u,v⟩ := ih _ l
        have d := Prod.mk.inj e
        exact ⟨y,j,d.1.symm.trans u,d.2.symm.trans v⟩
      exact ih x k
    rcases List.mem_cons.mp m with rfl|k
    · exact ⟨_,List.mem_cons_self,rfl,rfl⟩
    obtain ⟨y,j,u,v⟩ := ih _ k
    exact ⟨y,List.mem_cons_of_mem _ j,u,v⟩

theorem coverage (x : Mask) (m : x ∈ R) :
    ∃ y ∈ collapse R, key x = key y ∧ (x ^^^ y) &&& TwoHoles.in12 = 0 := by
  obtain ⟨y,v,e,h⟩ := coverageFull x m
  refine ⟨y,v,e,?_⟩
  unfold TwoHoles.in12 stripe
  unfold Triple.ext stripe at h
  bv_decide
end MC.Cut.Strip.Fold.Triad.Exterior
