import SpanReplay
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
def reach (D Z : BitVec 16) := BitVec.ofBoolListLE (keys.map fun u =>
  member D u && (member Z u || keys.any (fun v => member Z v && member Z (v ^^^ u))))

def finalSet (D : BitVec 16) := ((List.range 11).foldl (fun z _ => reach D z) (0x117 : BitVec 16))

theorem reaches : ∀ D : BitVec 16, atoms4.all (member D) → closed D (finalSet D) := by
  native_decide

def complete (D : BitVec 16) := keys.all (fun u => !member D u || member (finalSet D) u)

theorem feasible (p : Valid F) : complete (book F 7) := by
  have l := closedCover p _ (reaches _ (fixes 7 (by decide) F p))
  unfold complete;apply List.all_eq_true.mpr
  intro x _
  by_cases z : member (book F 7) x
  · simp [l _ z]
  simp [z]

theorem limit : ∀ D : BitVec 16, atoms4.all (member D) → complete D →
    ∀ x : Nib, member D x → x ≠ 0 → ∃ f : Nib, dot f x ∧
      (extra D x f).length + 2 * side f ≤ 6 := by native_decide

theorem midCount : ∀ T : Nib, ∀ f : Nib,
    damages (project 7 (Replay.spread 7 T) f) 3 + damages (project 7 (Replay.spread 7 T) f) 4
      ≤ 2 * side f := by native_decide
end SpanX

end
end MC.Cut.Strip.Fold
