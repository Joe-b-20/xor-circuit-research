import CollapseBound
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

/-- Stop on entering a destination with zero extension, rather than
following a nonzero edge that cancels the extension at the parent. -/
def reset (g : Gate) := incoming g && ext (val g) == 0 && ext (edge g) != 0
def keepEntry (g : Gate) := incoming g && !reset g
def resetRoots (F : List Gate) := (F.filter reset).map val ++ base F

theorem resetIncoming (h : reset g) : incoming g := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
theorem keepIncoming (h : keepEntry g) : incoming g := (Bool.and_eq_true_iff.mp h).1
theorem resetDry (h : reset g) : ext (val g) = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2

theorem keepSplit (g : Gate) :
    (keepEntry g && ext (edge g) != 0) = extEntry g := by
  unfold keepEntry extEntry reset
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne,Bool.and_eq_true, Bool.not_eq_true']
  grind only
end MC.Cut.Strip.Fold.Triad.Exterior
