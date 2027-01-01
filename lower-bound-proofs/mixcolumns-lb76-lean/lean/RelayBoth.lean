import RelayStrict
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

/-- This test covers all 510 ordered block/stripe placements, including
those that never reach the more restrictive 22-row list. -/
theorem allGeometry : ∀ r ∈ blocks, ∀ s ∈ blocks, r < s →
    ∀ t ∈ positions, ∀ w ∈ positions, hiddenGroup r t → hiddenGroup s w →
    9 ≤ capacity r t s w →
    (blind r t ∧ t ≠ w ∧ w ≠ 7) ∨ (blind s w ∧ w ≠ t ∧ t ≠ 7) ∨
    ((simpleSide r t s w ∨ simpleSide s w r t) ∧ (t ≠ 7 ∨ apart r s)) := by
  native_decide

theorem ordered79 (p : Valid F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (a : r ∈ affected F) (d : s ∈ affected F) (ord : r < s)
    (b : Band F r t X) (c : Band F s w Y) (j : ¬Forked F r) (l : ¬Forked F s) :
    79 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro z
  obtain ⟨ρ,e⟩ := editExists p
  obtain ⟨u,v⟩ := zonePrice b c p k e
  have geo := allGeometry _ (List.mem_filter.mp a).1 _ (List.mem_filter.mp d).1 ord
    t b.pos w c.pos (b.hiddenGroup' p) (c.hiddenGroup' p) (by omega)
  rcases geo with ⟨o,tw,h⟩|⟨o,tw,h⟩|⟨q,y⟩
  · exact Nat.not_le_of_gt z (strictHybrid p k b c j o tw h)
  · exact Nat.not_le_of_gt z (strictHybrid p (fun _ m => (k _ m).symm) c b l o tw h)
  have u1 : X ≠ Y ∨ apart r s := by
    rcases y with h|h
    · left;intro eq
      have all : Global F t X := by
        refine ⟨p,b.st,b.pos,b.lane,b.ne,?_⟩
        intro i _ m
        rcases k i (affectedOf p m) with h|h
        · rw [h] at m;exact b.imports _ m
        rw [h] at m;exact (c.imports _ m).trans eq.symm
      have := all.lower r;rw [if_neg h] at this;omega
    exact .inr h
  rcases q with q|q
  · exact Nat.not_le_of_gt z (pairApart p k b c u1 j l q)
  exact Nat.not_le_of_gt z (pairApart p (fun _ m => (k _ m).symm) c b
    (u1.imp Ne.symm reverseApart) l j q)

/-- No routing-cost restriction. -/
theorem corridors79 (p : Valid F) (z : SplitCase F) : 79 ≤ F.length := by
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
  exact ordered79 p k a d lt b c (noBranch z a) (noBranch z d)

theorem branch79 (p : Valid F) (l : F.length ≤ 78) (e : (affected F).length = 2) :
    1 ≤ (branchBlocks F).length := by
  apply Nat.le_of_not_gt;intro n
  have s : SplitCase F := by
    refine ⟨e,fun r u => straightOf p r ?_⟩
    intro b
    have y : r ∈ branchBlocks F := List.mem_filter.mpr ⟨u,decide_eq_true b⟩
    have := List.length_pos_of_mem y;omega
  have := corridors79 p s;omega

theorem floor79 (p : Valid F) (v : routedCost F ≤ 92) : 79 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  have b := Trail.pressure p
  have a := minimumTwo p (by omega)
  have := branch79 p (by omega) (by omega)
  omega

end
end MC.Cut.Strip.Fold
