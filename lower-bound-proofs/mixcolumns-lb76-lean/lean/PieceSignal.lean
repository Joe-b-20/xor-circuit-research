import PieceRead
import DualFloor

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
variable {t : Bool} {D : Test} {W : Word} {x : Mask}

theorem cell (t : Bool) (x : Mask) (i : x ∈ core t) (y : Mask) (j : y ∈ core t) :
    read t (originKey t x) y =
      ((x == y) ^^ (inputs.contains x && y.getLsbD (inputs.idxOf x))) := by
  have q : (core t).all fun a => (core t).all fun b =>
      read t (originKey t a) b ==
        ((a == b) ^^ (inputs.contains a && b.getLsbD (inputs.idxOf a))) := by
    cases t <;> native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp q _ i) _ j)

theorem boundaryRead (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0)
    (i : x ∈ core t) : signal t W (originKey t x) = W.contains x := by
  have aux (A : Word) (a : A ⊆ core t) :
      signal t A (originKey t x) =
        (parity (fun y => x == y) A ^^ (inputs.contains x && (xx A).getLsbD (inputs.idxOf x))) := by
    induction A with
    | nil => simp [signal,parity,xx]
    | cons y A ih =>
      obtain ⟨j,b⟩ := List.cons_subset.mp a
      change (read t (originKey t x) y ^^ signal t A (originKey t x)) =
        (((x == y) ^^ parity (fun w => x == w) A) ^^
          (inputs.contains x && (y ^^^ xx A).getLsbD (inputs.idxOf x)))
      rw [cell t x i y j,ih b,BitVec.getLsbD_xor];bv_decide
  rw [aux W s,evalOne n,z];simp

theorem exposedPiece (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) :
    (exposed t (signal t W)).Perm W := by
  have d : (core t).Nodup := by cases t <;> native_decide
  apply same (show (exposed t (signal t W)).Nodup by unfold exposed support;exact d.filter _) n
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem,exposed,support,List.mem_filter]
  exact ⟨fun ⟨i,j⟩ => List.contains_iff_mem.mp ((boundaryRead n s z i).symm.trans j),
    fun m => ⟨s m,(boundaryRead n s z (s m)).trans (List.contains_iff_mem.mpr m)⟩⟩

theorem recover (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0)
    (a : Additive D) (e : W.Perm (exposed t D)) : signal t W = D := by
  let H := fun x => signal t W x ^^ D x
  have b : Additive H := by
    intro x y
    unfold H
    rw [signalAdd t W,a]
    bv_decide
  funext x
  apply Classical.byContradiction
  intro k
  have h : H x = true := by unfold H;cases j : signal t W x <;> cases l : D x <;> simp_all
  obtain ⟨y,yy⟩ := List.exists_mem_of_length_pos (exposedPos t b ⟨x,h⟩)
  obtain ⟨m,u⟩ := List.mem_filter.mp yy
  have r : W.contains y = D (originKey t y) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,e.mem_iff,exposed,support,List.mem_filter,m,true_and]
  change H (originKey t y) = true at u
  unfold H at u
  rw [boundaryRead n s z m,r,Bool.xor_self] at u
  contradiction

#print axioms MC.Pieces.exposedPiece
#print axioms MC.Pieces.recover
end MC.Pieces
