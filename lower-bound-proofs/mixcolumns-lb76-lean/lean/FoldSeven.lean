import FoldArms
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

def remaining := feasible.filter fun (_,_,t,w) => t == 7 || w == 7

theorem lastCount : remaining.Nodup ∧ remaining.length = 22 ∧
    (remaining.filter (fun (r,s,t,w) => capacity r t s w == 16)).length = 17 ∧
    (remaining.filter (fun (r,s,t,w) => capacity r t s w == 20)).length = 5 := by native_decide

open Classical
theorem ordinaryPair (p : Valid F) (b : Band F r t X) (c : Band F s w Y)
    (k : ∀ h ∈ affected F, h = r ∨ h = s) (n : X ≠ Y)
    (tw : t ≠ w) (a : t ≠ 7) (d : w ≠ 7) : 78 ≤ F.length := by
  have z : ∀ r, ∀ l ∈ arrivals F r, plane X Y (signal F l) := by
    intro i l h
    rcases k _ (affectedOf p h) with e|e
    · rw [e] at h;exact .inr (.inl (b.imports _ h))
    rw [e] at h;exact .inr (.inr (.inl (c.imports _ h)))
  have h := doublePrice p b.pos c.pos b.lane c.lane b.st c.st b.ne c.ne tw z
  simp only [tariff,if_neg a,if_neg d] at h
  have := saveFour p b c n;omega

def SevenSplit (F : List Gate) :=
  SplitCase F ∧ DistinctImports F ∧
  ∃ r s t w X Y, affected F = [r,s] ∧ Band F r t X ∧ Band F s w Y ∧ X ≠ Y ∧
    (r,s,t,w) ∈ remaining ∧ (t = 7 ∨ w = 7) ∧ (t = w → r = 2 ∧ s = 6 ∧ t = 7) ∧
    4 ≤ (F.filter (zeroGate F X Y)).length ∧
    ∀ ρ, Edit F ρ → 3 ≤ savings F ρ ∧ 87 + savings F ρ ≤ F.length + Ripple.changed ρ ∧
      13 ≤ Ripple.changed ρ ∧ Ripple.changed ρ ≤ capacity r t s w

theorem focus92 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ (SevenSplit F ∨ Ripple.Focus92 F) := by
  obtain ⟨o,q⟩ := narrow92 p l v
  refine ⟨o,q.imp_left ?_⟩
  rintro ⟨z,d,r,s,t,w,X,Y,h,b,c,n,a,e,g⟩
  have k : ∀ i ∈ affected F, i = r ∨ i = s := by simp [h]
  have y : t = 7 ∨ w = 7 := by
    by_cases u : t = 7
    · exact .inl u
    by_cases j : w = 7
    · exact .inr j
    have tw : t ≠ w := fun a => u (e a).2.2
    have := ordinaryPair p b c k n tw u j;omega
  refine ⟨z,d,r,s,t,w,X,Y,h,b,c,n,List.mem_filter.mpr ⟨a,?_⟩,y,e,saveFour p b c n,g⟩
  exact Bool.or_eq_true_iff.mpr (y.imp beq_iff_eq.mpr beq_iff_eq.mpr)

end
end MC.Cut.Strip.Fold
