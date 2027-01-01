import CoverEight
import BranchBill
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 300000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}

def directRows (F : List Gate) := shortRows.filter fun x =>
    (stage F).any fun y => (stage F).contains (x ^^^ y)

def codes (F : List Gate) := (F.filter (outside F)).map (fun g => code (val g))
def easy (F : List Gate) (x : Mask) := x ∈ stage F ∨ x ∈ shortRows ∨ code x = 0

theorem easyOr (p : Valid F) (a : x ∈ wires F) (q : Triple.quiet x) :
    easy F x ∨ (code x ∈ codes F ∧ code x ≠ 0) := by
  by_cases e : easy F x
  · exact .inl e
  have n : x ∉ stage F := fun s => e (.inl s)
  have r : x ∉ shortRows := fun s => e (.inr (.inl s))
  have z : code x ≠ 0 := fun s => e (.inr (.inr s))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro h; apply z; unfold code nib; unfold stripe at h; bv_decide
  rcases List.mem_append.mp a with t|t
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp t
    have d : g ∈ F.filter (outside F) :=
      List.mem_filter.mpr ⟨m,by simp [outside,q,n,r];exact u⟩
    exact .inr ⟨List.mem_map_of_mem d,z⟩
  exact (n ((stageInfo p.fr).1 t)).elim

theorem thinStage (p : Valid F) (s : x ∈ stage F) : thin (code x) := by
  have t := (stageInfo p.fr).2.2.1 x s
  have a := t 4 (by decide)
  have b := t 5 (by decide)
  have c := t 6 (by decide)
  unfold localTo stripe nib at a b c
  unfold thin code nib
  bv_decide

theorem easyAvail (p : Valid F) (a : easy F x) : available (code x) := by
  rcases a with s|s|s
  · exact Bool.or_eq_true_iff.mpr (.inl (decide_eq_true (thinStage p s)))
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (by
      rw [←goals];exact List.mem_map_of_mem s)))
  rw [s];decide

theorem easyDifferent {v : Mask} (p : Valid F) (m : v ∈ shortRows) (z : x ≠ v) (a : easy F x) :
    code x ≠ code v := by
  intro e
  rcases a with s|s|s
  · have h := thinStage p s
    rw [e] at h
    exact of_decide_eq_true (List.all_eq_true.mp (show shortRows.all
      (fun v => decide (¬thin (code v))) by native_decide) _ m) h
  · have t := List.all_eq_true.mp (show shortRows.all (fun x => shortRows.all
        (fun v => decide (x ≠ v → code x ≠ code v))) by native_decide) _ s
    exact of_decide_eq_true (List.all_eq_true.mp t _ m) z e
  exact of_decide_eq_true (List.all_eq_true.mp (show shortRows.all
      (fun v => decide (code v ≠ 0)) by native_decide) _ m) (e.symm.trans s)

theorem easyStage {v : Mask} (p : Valid F) (m : v ∈ shortRows) (z : x ≠ v) (w : y ≠ v)
    (a : easy F x) (b : easy F y) (k : code x ^^^ code v = code y) : x ∈ stage F := by
  rcases a with s|s|s
  · exact s
  · have t := List.all_eq_true.mp (show shortRows.all (fun x => shortRows.all
        (fun v => decide (x ≠ v → available (code x ^^^ code v) = false))) by native_decide) _ s
    have h := of_decide_eq_true (List.all_eq_true.mp t _ m) z
    rw [k,easyAvail p b] at h;contradiction
  exact (easyDifferent p m w b (by rw [←k,s];bv_decide)).elim
