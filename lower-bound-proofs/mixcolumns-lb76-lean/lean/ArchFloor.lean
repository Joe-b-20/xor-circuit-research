import ArchHybrid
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

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
theorem ordered80 (p : Valid F) (rich : Rich F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (a : r ∈ affected F) (d : s ∈ affected F) (ord : r < s)
    (b : Band F r t X) (c : Band F s w Y) (j : ¬Forked F r) (l : ¬Forked F s) :
    80 ≤ F.length := by
  by_cases ht : t = 7
  · subst t
    by_cases hw : w = 7
    · subst w;exact both7 p rich k a d ord b c j l
    exact hybrid80 p k b c j rich hw
  by_cases hw : w = 7
  · subst w
    exact hybrid80 p (fun _ m => (k _ m).symm) c b l rich ht
  have := common82 p b c k ht hw
  omega

theorem corridors80 (p : Valid F) (rich : Rich F) (z : SplitCase F) : 80 ≤ F.length := by
  have e : ∃ r s, affected F = [r,s] := by
    have a := z.1
    match y : affected F with
    | [] => simp [y] at a
    | [_] => simp [y] at a
    | [r,s] => exact ⟨r,s,rfl⟩
    | _::_::_::_ => simp [y] at a
  obtain ⟨r,s,h⟩ := e
  have a : r ∈ affected F := by simp [h]
  have d : s ∈ affected F := by simp [h]
  have k : ∀ i ∈ affected F, i = r ∨ i = s := by simp [h]
  have nd : (affected F).Pairwise (· < ·) :=
    (show blocks.Pairwise (· < ·) by decide).filter _
  have lt : r < s := by simpa [h] using nd
  obtain ⟨_,m,X,mx,nx,j⟩ := z.2 _ a
  obtain ⟨_,y,Y,my,ny,u⟩ := z.2 _ d
  obtain ⟨t,tx,hx⟩ := laneStage p mx nx
  obtain ⟨w,ty,hy⟩ := laneStage p my ny
  have b : Band F r t X := ⟨tx,hx,mx,nx,m,j⟩
  have c : Band F s w Y := ⟨ty,hy,my,ny,y,u⟩
  exact ordered80 p rich k a d lt b c (noBranch z a) (noBranch z d)

theorem branch80 (p : Valid F) (rich : Rich F) (l : F.length ≤ 79) (e : (affected F).length = 2) :
    1 ≤ (branchBlocks F).length := by
  apply Nat.le_of_not_gt;intro n
  have s : SplitCase F := by
    refine ⟨e,fun r u => straightOf p r ?_⟩
    intro b
    have y : r ∈ branchBlocks F := List.mem_filter.mpr ⟨u,decide_eq_true b⟩
    have := List.length_pos_of_mem y;omega
  have := corridors80 p rich s;omega

theorem floor80 (p : Valid F) (v : routedCost F ≤ 92) : 80 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  have b := Trail.pressure p
  have a := minimumTwo p (by omega)
  have rich := richOf p (by omega)
  have := branch80 p rich (by omega) (by omega)
  omega

theorem short79 (p : Valid F) (h : F.length ≤ 79) :
    93 ≤ routedCost F ∧ 14 + Routes.absent F ≤ repeats F := by
  have e : 93 ≤ routedCost F := by
    apply Nat.le_of_not_gt;intro l
    have := floor80 p (by omega);omega
  have := Routes.balance F;omega
end Bridge

end
end MC.Cut.Strip.Fold
