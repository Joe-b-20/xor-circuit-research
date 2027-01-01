import PiecePartition
import DistinctEdges
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
variable {t : Bool} {W : Word} {p : Piece}

theorem evenWord (s : W ⊆ core t) (z : xx W = 0) : W.length % 2 = 0 := by
  have even (L : Word) (sub : L ⊆ core t) : oddMask (xx L) = decide (L.length % 2 = 1) := by
    induction L with
    | nil => decide
    | cons x L ih =>
      obtain ⟨m,j⟩ := List.cons_subset.mp sub
      change oddMask (x ^^^ xx L) = _
      rw [odd_additive,boundary_odd _ _ m,ih j,List.length_cons]
      apply Bool.eq_iff_iff.mpr
      simp;omega
  have e := even W s
  rw [z,show oddMask 0 = false by decide] at e
  have r := of_decide_eq_false e.symm
  omega

theorem shortest (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) :
    W.length = 0 ∨ 6 ≤ W.length := by
  have r := evenWord s z
  match W with
  | [a,b] =>
    have eq : a ^^^ b = 0 := by simpa [xx] using z
    have h : a = b := by bv_decide
    exact False.elim ((List.nodup_cons.mp n).1 (by simp [h]))
  | [a,b,c,d] =>
    have eq : a ^^^ b = c ^^^ d := by
      change a ^^^ (b ^^^ (c ^^^ (d ^^^ 0#32))) = 0 at z
      bv_decide
    have mi := sidon (s (by simp : a ∈ [a,b,c,d])) (s (by simp : b ∈ [a,b,c,d]))
      (s (by simp : c ∈ [a,b,c,d])) (s (by simp : d ∈ [a,b,c,d])) eq
    exact False.elim ((List.nodup_cons.mp n).1 (by simpa using mi))
  | [_] | [_,_,_] | [_,_,_,_,_] => simp only [List.length_cons,List.length_nil] at r;omega
  | [] => exact .inl rfl
  | _::_::_::_::_::_::_ => right;simp only [List.length_cons];omega

theorem evenProgram (a : Good p) (s : p.word ⊆ core t) : p.gates.length % 2 = 0 := by
  have one (W : Word) : parity (fun _ => true) W = decide (W.length % 2 = 1) := by
    induction W with
    | nil => rfl
    | cons x L ih =>
      change (true ^^ parity _ L) = _
      rw [ih,List.length_cons]
      apply Bool.eq_iff_iff.mpr;simp;omega
  have size (L : Program) : (L.flatMap eqn).length = 3*L.length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih,show (eqn g).length = 3 from rfl];omega
  have h := a.parityEq (fun _ => true)
  rw [one,one,size,evenWord s a.zero] at h
  have w := of_decide_eq_false (show decide (3*p.gates.length % 2 = 1) = false from h.symm)
  omega

def atom (p : Piece) := p.gates.length == 4 && p.word.length == 6

theorem bounds (a : Good p) (s : p.word ⊆ core t) :
    2*p.word.length ≤ 3*p.gates.length ∧
    (atom p = false → 3*p.word.length ≤ 4*p.gates.length) ∧
    (2*p.word.length = 3*p.gates.length ↔ atom p = true) := by
  have h := shortest a.nd s a.zero
  have k := evenWord s a.zero
  have u := a.used
  have v := a.cost
  simp only [atom,Bool.eq_false_iff,ne_eq,Bool.and_eq_true,beq_iff_eq]
  omega

theorem atomCounts (e : atom p = true) : p.gates.length = 4 ∧ p.word.length = 6 := by
  simpa only [atom,Bool.and_eq_true,beq_iff_eq] using e

end MC.Pieces
