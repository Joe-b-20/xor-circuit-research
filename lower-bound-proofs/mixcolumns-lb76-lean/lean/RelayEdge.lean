import RelayCommon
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
variable {o : Spot}

theorem below79 (p : Valid F) (l : F.length ≤ 78) :
    93 ≤ routedCost F ∧ 15 + Routes.absent F ≤ repeats F := by
  have h : 93 ≤ routedCost F := Nat.le_of_not_gt fun x => by
    have := floor79 p (by omega);omega
  have := Routes.balance F;omega

theorem limit93 (p : Valid F) (l : F.length ≤ 78) (v : routedCost F ≤ 93) :
    routedCost F = 93 ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧ ∃ r s, At93 F r s := by
  have z := minimumTwo p (by omega)
  have b := Trail.pressure p
  have e : (affected F).length = 2 := by omega
  have := branch79 p l e
  have n : (branchBlocks F).length = 1 := by omega
  refine ⟨by omega,e,n,?_⟩
  have eq : ∃ s, branchBlocks F = [s] := by
    match h : branchBlocks F with
    | [] => simp [h] at n
    | [s] => exact ⟨s,rfl⟩
    | _::_::_ => simp [h] at n
  obtain ⟨s,es⟩ := eq
  have m : s ∈ branchBlocks F := by simp [es]
  obtain ⟨y,d⟩ := List.mem_filter.mp m
  have law : ¬Single F (atBlock s) ∨ Forked F s := of_decide_eq_true d
  have pick : ∃ r ∈ affected F, r ≠ s ∧ ∀ i ∈ affected F, i = r ∨ i = s := by
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    match h : affected F with
    | [] => simp [h] at e
    | [_] => simp [h] at e
    | [i,j] =>
      simp [h] at nd y
      rcases y with rfl|rfl
      · exact ⟨j,by simp,Ne.symm nd,by simp [or_comm]⟩
      exact ⟨i,by simp,nd,by simp⟩
    | _::_::_::_ => simp [h] at e
  obtain ⟨r,x,ne,k⟩ := pick
  have plain : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
    intro u
    have m : r ∈ branchBlocks F := List.mem_filter.mpr ⟨x,decide_eq_true u⟩
    exact ne (by simpa [es] using m)
  have a : CanSave F r 2 := by
    have t := floorIn p r
    rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp x).2),if_neg plain] at t
  have b : CanSave F s 3 := by
    have t := floorIn p s
    rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp y).2),if_pos law] at t
  have u := (List.mem_filter.mp x).1;have w := (List.mem_filter.mp y).1
  refine ⟨r,s,ne,x,y,k,straightOf p r plain,law,?_,?_⟩
  · intro i t;have := localPairCap p v u w ne t b;omega
  intro i t;have := localPairCap p v u w ne a t;omega


def Edge93 (F : List Gate) (s : Nat) :=
  ((arrivals F s).length = 1 ∧ Forked F s) ∨
  (∃ Y, Band F s 7 Y ∧ Forked F s) ∨
  ThreeWay F s

theorem At93.edge (q : At93 F r s) (p : Valid F) (l : F.length ≤ 78) :
    ∃ t X, Band F r t X ∧ ¬Forked F r ∧ Edge93 F s := by
  obtain ⟨⟨_,_,_,_,_,_,_,nf,_⟩,m,X,u,z,e⟩ := q.simple
  obtain ⟨t,v,k⟩ := laneStage p u z
  have b : Band F r t X := ⟨v,k,u,z,m,e⟩
  refine ⟨t,X,b,nf,?_⟩
  obtain ⟨_,n,y⟩ := q.bound p
  match g : arrivals F s with
  | [] =>
    obtain ⟨i,j,h,k,_,a⟩ := originIn p (r:=s) (of_decide_eq_true (List.mem_filter.mp q.right).2)
    have w := (fromEntry p (r:=s) (a:=(j,h)) (t:=i) (entryMem.mpr ⟨a,k⟩)).1
    rw [g] at w;contradiction
  | [a] => exact .inl ⟨by simp [g],q.one p g⟩
  | [a,d] =>
    have ma : a ∈ arrivals F s := by simp [g]
    have neq : a ≠ d := by
      have nd : (arrivals F s).Nodup := (slotsDistinct p).filter _
      simpa [g] using nd
    have ne := (arrival.mp ma).2.2.2
    have eq : signal F a = signal F d := by
      rcases forced (a:=a) (b':=d) (d:=d) p (y (by simp [g])) ma (by simp [g]) with h|h|h
      · exact h
      · exact h
      exact (ne (by simpa using h)).elim
    have st := equalStage p ma (by simp [g]) neq eq
    obtain ⟨w,a1,a2⟩ := laneStage p st ne
    have c : Band F s w (signal F a) := ⟨a1,a2,st,ne,by simp [g],by simp [g,eq]⟩
    have last : w = 7 := by
      by_cases h : w = 7
      · exact h
      by_cases e : t = 7
      · subst t
        have := strictHybrid p q.cover b c nf (lastHidden b p) (Ne.symm h) h
        omega
      have := common82 p b c q.cover e h
      omega
    subst w
    have fk : Forked F s := by
      by_cases f : Forked F s
      · exact f
      rcases Nat.lt_or_gt_of_ne q.rs with a|a
      · have := ordered79 p q.cover q.left q.right a b c nf f;omega
      have := ordered79 p (fun _ m => (q.cover _ m).symm) q.right q.left a c b f nf;omega
    exact .inr (.inl ⟨_,c,fk⟩)
  | [a,d,o] => exact .inr (.inr (q.three p g))
  | _::_::_::_::_ => simp [g] at n

end
end MC.Cut.Strip.Fold
