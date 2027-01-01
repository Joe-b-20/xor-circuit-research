import FoldZonePrice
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
abbrev Layout := Nat × Nat × Nat × Nat

def rows := blocks.flatMap fun r => blocks.flatMap fun s =>
  positions.flatMap fun t => positions.map fun w => (r,s,t,w)
def hiddenGroup (r t : Nat) := positions.any fun i => block i == r && !Portals.view i t
def setups := rows.filter fun (r,s,t,w) => decide (r < s) && hiddenGroup r t && hiddenGroup s w
def feasible := setups.filter fun (r,s,t,w) => decide (13 ≤ capacity r t s w)

theorem sizes : setups.Nodup ∧ setups.length = 510 ∧ feasible.Nodup ∧ feasible.length = 51 ∧
    feasible.filter (fun (_,_,t,w) => t == w) = [(2,6,7,7)] ∧
    (feasible.filter (fun (r,s,t,w) => capacity r t s w == 16)).length = 43 ∧
    (feasible.filter (fun (r,s,t,w) => capacity r t s w == 20)).length = 8 := by
  native_decide

open Classical
variable {w : Nat} {X Y : Mask}
theorem Band.hiddenGroup' (b : Band F r t X) (p : Valid F) : hiddenGroup r t := by
  obtain ⟨⟨i,g⟩,a⟩ := List.exists_mem_of_length_pos
    (show 0 < (arrivals F r).length by rw [b.count];decide)
  exact List.any_eq_true.mpr ⟨i,(List.mem_filter.mp (arrival.mp a).2.1).1,
    Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (arrival.mp a).2.2.1,by simp [b.hide p a]⟩⟩

def TightSplit (F : List Gate) :=
  SplitCase F ∧ DistinctImports F ∧
  ∃ r s t w X Y, affected F = [r,s] ∧ Band F r t X ∧ Band F s w Y ∧ X ≠ Y ∧
    (r,s,t,w) ∈ feasible ∧ (t = w → r = 2 ∧ s = 6 ∧ t = 7) ∧
    ∀ ρ, Edit F ρ → 3 ≤ savings F ρ ∧ 87 + savings F ρ ≤ F.length + Ripple.changed ρ ∧
      13 ≤ Ripple.changed ρ ∧ Ripple.changed ρ ≤ capacity r t s w

theorem narrow92 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ (TightSplit F ∨ Ripple.Focus92 F) := by
  obtain ⟨o,q⟩ := fork92 p l v
  refine ⟨o,q.imp_left ?_⟩
  rintro ⟨z,n⟩
  refine ⟨z,n,?_⟩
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
    have U (i) (v : i ∈ affected F) (a) (e : a ∈ arrivals F i) : signal F a = X := by
      rcases k _ v with rfl|rfl
      · exact j _ e
      exact u _ e
    obtain ⟨i,iv,o,ov,_,a,ma,d,md,y⟩ := n
    exact y ((U _ iv _ ma).trans (U _ ov _ md).symm)
  obtain ⟨cap,g⟩ := needFour b c p k ne l
  have inRows : (r,s,t,w) ∈ rows :=
    List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp a).1,List.mem_flatMap.mpr
      ⟨s,(List.mem_filter.mp d).1,List.mem_flatMap.mpr ⟨t,tx,List.mem_map.mpr ⟨w,ty,rfl⟩⟩⟩⟩
  have f : (r,s,t,w) ∈ feasible := List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨inRows,by simp [lt,b.hiddenGroup' p,c.hiddenGroup' p]⟩,decide_eq_true cap⟩
  refine ⟨r,s,t,w,X,Y,h,b,c,ne,f,?_,g⟩
  intro eq
  have z := sizes.2.2.2.2.1
  have w1 : (r,s,t,w) ∈ [(2,6,7,7)] := by rw [←z];exact List.mem_filter.mpr ⟨f,beq_iff_eq.mpr eq⟩
  simp at w1;omega

end
end MC.Cut.Strip.Fold
