import FoldUndo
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
variable {w : Nat} {X Y : Mask}
open Classical

def tariff (t : Nat) := if t = 7 then 13 else 7

theorem chooseMap (p : Valid F) (a : t ∈ positions) (m : localTo t X) (x : X ∈ stage F)
    (h : X ≠ 0) : ∃ f : Nib, dot f (nib t X) ∧
    (extra (book F t) (nib t X) f).length + globalCost (t == 7) f ≤ tariff t := by
  have M : member (book F t) (nib t X) := by
    rw [index,spreadEq a m];exact List.mem_cons_of_mem _ x
  have n : nib t X ≠ 0 := by
    intro z
    have y := MC.Cut.extract t a X 0 (z.trans (nib0 t).symm)
    rw [show X &&& stripe t = X from m] at y
    exact h (by simpa using y)
  by_cases z : t = 7
  · rw [beq_iff_eq.mpr z,tariff,if_pos z]
    exact globalTable _ (fixes _ a _ p) _ M n
  obtain ⟨f,c,v⟩ := catalogue _ (fixes _ a _ p) _ M n false
  refine ⟨f,c,?_⟩
  rw [show (t == 7) = false by simp [z],tariff,if_neg z]
  change _ + (side f + diag f) ≤ (if atoms4.contains (nib t X) then 6 else 7) at v
  change _ + (side f + diag f) ≤ _
  split at v <;> omega

def zeroGate (F : List Gate) (X Y : Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (plane X Y g.1 ∨ plane X Y g.2 ∨ plane X Y (val g)))

/-- All imports may be in any blocks. The two masks can each occur
arbitrarily many times, including together at the same gate. -/
theorem doublePrice (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (tw : t ≠ w)
    (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) :
    88 + (F.filter (zeroGate F X Y)).length ≤ F.length + tariff t + tariff w := by
  obtain ⟨f,c,h⟩ := chooseMap p a m x nx
  obtain ⟨u,l,k⟩ := chooseMap p b n y ny
  obtain ⟨hx,hy⟩ := zeroBoth a b tw m n c l
  obtain ⟨P,v,e,o⟩ := planDouble p a b m n x y tw f u
  obtain ⟨Q,d,_,s,j⟩ := linearRun p (doubleAdd t w X Y f u)
    (fun _ => doubleFits p a b m n z hx hy) v e p.ok.1 (List.Subset.refl _)
  let R := double t w X Y f u
  change Bundle.totalCost Q + (F.filter (freeMap F R)).length + kept F ≤ _ at j
  have cov (g) (a : zeroGate F X Y g) : freeMap F R g := by
    have kill (x) (m : plane X Y x) : R x = 0 := by
      rcases m with h|h|h|h <;> rw [h] <;> unfold R
      · simp [double,project,dot,nib0]
      · exact hx
      · exact hy
      rw [doubleAdd,hx,hy];simp
    obtain ⟨r,w⟩ := of_decide_eq_true a
    exact decide_eq_true ⟨r,w.imp (kill _) (fun o => o.imp (kill _) (kill _))⟩
  have v1 : F.filter (zeroGate F X Y) ⊆ F.filter (freeMap F R) := fun _ m =>
    List.mem_filter.mpr ((List.mem_filter.mp m).imp_right (cov _))
  have q := subLen ((gatesND p.fr).filter _) v1
  have a1 := d.finish s (B:=fun i => repairAt 8 t f i + repairAt 8 w u i)
    (fun _ di => patchDouble p x y di t w f u)
  rw [sumDouble a b] at a1;omega

end
end MC.Cut.Strip.Fold
