import RelayRate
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

/-- At any routed cost, two nonbranching channels suffice to reach 78. -/
theorem corridors78 (p : Valid F) (z : SplitCase F) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro small
  have l : F.length ≤ 77 := by omega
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

  have ne : X ≠ Y := by
    intro H;subst Y
    have U : Global F t X := by
      refine ⟨p,mx,tx,hx,nx,?_⟩
      intro i a m
      rcases k _ (affectedOf p m) with e|e
      · rw [e] at m;exact j _ m
      rw [e] at m;exact u _ m
    exact Nat.not_le_of_gt small (U.twoBlocks (Nat.ne_of_lt lt) (by omega) (by omega))
  obtain ⟨cap,g⟩ := needFour b c p k ne l
  have inRows : (r,s,t,w) ∈ rows :=
    List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp a).1,List.mem_flatMap.mpr
      ⟨s,(List.mem_filter.mp d).1,List.mem_flatMap.mpr ⟨t,tx,List.mem_map.mpr ⟨w,ty,rfl⟩⟩⟩⟩
  have f : (r,s,t,w) ∈ feasible := List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨inRows,by simp [lt,b.hiddenGroup' p,c.hiddenGroup' p]⟩,decide_eq_true cap⟩

  have same : t = w → r = 2 ∧ s = 6 ∧ t = 7 := by
    intro eq
    have list := sizes.2.2.2.2.1
    have w1 : (r,s,t,w) ∈ [(2,6,7,7)] := by rw [←list];exact List.mem_filter.mpr ⟨f,beq_iff_eq.mpr eq⟩
    simp at w1;omega
  have last : t = 7 ∨ w = 7 := by
    by_cases o : t = 7
    · exact .inl o
    by_cases e : w = 7
    · exact .inr e
    exact (Nat.not_le_of_gt small (ordinaryPair p b c k ne (fun y => o (same y).2.2) o e)).elim
  have x1 : (r,s,t,w) ∈ remaining :=
    List.mem_filter.mpr ⟨f,Bool.or_eq_true_iff.mpr (last.imp beq_iff_eq.mpr beq_iff_eq.mpr)⟩
  have n : DistinctImports F := by
    obtain ⟨u1,v1⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by omega)
    obtain ⟨u2,v2⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F s).length by omega)
    exact ⟨r,a,s,d,Nat.ne_of_lt lt,u1,v1,u2,v2,by rw [j _ v1,u _ v2];exact ne⟩
  exact Nat.not_le_of_gt small (splitBound p ⟨z,n,r,s,t,w,X,Y,h,b,c,ne,x1,last,same,saveFour p b c ne,g⟩)

def straight (F : List Gate) (r : Nat) :=
  Corridor F r ∧ (arrivals F r).length = 2 ∧
    ∃ T ∈ stage F, T ≠ 0 ∧ ∀ a ∈ arrivals F r, signal F a = T

theorem straightOf (p : Valid F) (r : Nat) (y : ¬(¬Single F (atBlock r) ∨ Forked F r)) :
    straight F r := by
  have f : ¬Forked F r := fun t => y (.inr t)
  obtain ⟨T,i,h,j,g,q⟩ := Classical.byContradiction (p:=Single F (atBlock r)) (fun l => y (.inl l))
  obtain ⟨d,z⟩ := singleExit p q f
  have eq (a) (u : a ∈ arrivals F r) : signal F a = T := by
    obtain ⟨l,b,c,n⟩ := arrival.mp u
    obtain ⟨t,w⟩ := bitOf n
    exact imported p q (a:=a) c ((portBit p l b).mp w)
  refine ⟨⟨T,i,h,j,g,d,q,f,z,fun _ _ => runsToExit p z⟩,?_,T,q.base,q.nz,eq⟩
  obtain ⟨t,w⟩ := bitOf q.nz
  rw [←twoImports p q w]
  apply Nat.le_antisymm
  · apply subLen ((slotsDistinct p).filter _)
    intro a u;exact intoEntry p u (by rw [eq a u];exact w)
  apply subLen (((slotsDistinct p).filter _).filter _)
  exact fun _ u => (fromEntry p u).1

theorem mustBranch (p : Valid F) (l : F.length ≤ 77) (e : (affected F).length = 2) :
    1 ≤ (branchBlocks F).length := by
  apply Nat.le_of_not_gt;intro n
  have s : SplitCase F := by
    refine ⟨e,fun r u => straightOf p r ?_⟩
    intro b
    have y : r ∈ branchBlocks F := List.mem_filter.mpr ⟨u,decide_eq_true b⟩
    have := List.length_pos_of_mem y;omega
  have := corridors78 p s;omega

end
end MC.Cut.Strip.Fold
