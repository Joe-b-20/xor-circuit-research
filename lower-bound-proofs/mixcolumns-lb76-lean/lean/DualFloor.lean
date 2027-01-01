import DualVolume
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 3800000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {W U : Word} {D : Test}

theorem basisHit (a : Additive D) (n : ∃ x, D x = true) : ∃ x ∈ inputs, D x = true := by
  obtain ⟨x,u⟩ := n
  apply Classical.byContradiction
  intro no
  have all (y) (i : y ∈ inputs) : D (x &&& y) = false := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp i
    change D (x &&& BitVec.twoPow 32 j) = false
    rw [BitVec.and_twoPow]
    split
    · exact Bool.eq_false_iff.mpr (fun s => no ⟨unit j,i,s⟩)
    exact nullTest a
  have fold (L : Word) (s : L ⊆ inputs) : D (x &&& xx L) = false := by
    induction L with
    | nil => rw [show x &&& xx [] = 0 by simp [xx]];exact nullTest a
    | cons y L ih =>
      obtain ⟨m,b⟩ := List.cons_subset.mp s
      have eq : x &&& xx (y::L) = (x &&& y) ^^^ (x &&& xx L) := by
        change x &&& (y ^^^ xx L) = _
        bv_decide
      rw [eq,a,all y m,ih b];rfl
  have g := fold inputs (List.Subset.refl _)
  have eq : x &&& xx inputs = x := by
    rw [show xx inputs = 0xffffffff#32 by decide]
    bv_decide
  rw [eq,u] at g
  exact Bool.false_ne_true g.symm

theorem exposedPos (t : Bool) (a : Additive D) (n : ∃ x, D x = true) :
    0 < (exposed t D).length := by
  have pre : inputs.all ((core t).map (originKey t)).contains := by
    cases t <;> native_decide
  obtain ⟨y,m,v⟩ := basisHit a n
  obtain ⟨x,b,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp pre _ m))
  exact List.length_pos_of_mem (a:=x) (List.mem_filter.mpr ⟨b,v⟩)

theorem zeroSix (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) (w : 0 < W.length) :
    6 ≤ W.length := by
  have even (L : Word) (sub : L ⊆ core t) : oddMask (xx L) = decide (L.length % 2 = 1) := by
    induction L with
    | nil => exact nullTest odd_additive
    | cons x L ih =>
      obtain ⟨m,j⟩ := List.cons_subset.mp sub
      change oddMask (x ^^^ xx L) = _
      rw [odd_additive,boundary_odd _ _ m,ih j,List.length_cons]
      apply Bool.eq_iff_iff.mpr
      simp;omega
  have e := even W s
  rw [z,nullTest odd_additive] at e
  have r := of_decide_eq_false e.symm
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
  | [_] | [_,_,_] | [_,_,_,_,_] => exact False.elim (r (by simp only [List.length_cons,List.length_nil]))
  | [] => simp at w
  | _::_::_::_::_::_::_ => simp only [List.length_cons];omega

/-- Every nonzero linear observation of the reverse tags gives an even
code weight of at least four. Its marked boundary has weight at least six. -/
theorem floor (p : Duality t F T U) (a : Additive D) (n : ∃ x, D x = true) :
    6 ≤ (exposed t D).length ∧ (exposed t D).length ≤ 2 * mass (!t) T D ∧
      mass (!t) T D % 2 = 0 ∧ 4 ≤ mass (!t) T D := by
  obtain ⟨L,d,s,z,r⟩ := boundaryCode p a
  have g := exposedPos t a n
  have k := zeroSix d s z (by rw [r.length_eq];exact g)
  rw [r.length_eq] at k
  have l := volume p a
  have b := evenMass p a
  exact ⟨k,l,b,by omega⟩
#print axioms MC.Dual.floor
end MC.Dual
