import PieceParity

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 5000000
set_option maxRecDepth 6500
variable {t : Bool} {D : Test} {U : Word} {F T L : Program} {B : Blocks}

def leaf (t : Bool) (T : Program) (x : Mask) :=
  (core t).contains x && degreeAt T x == 1
def leaves (t : Bool) (T : Program) (D : Test) :=
  (((wires T).filter D).filter (leaf t T)).length
def excess (T : Program) (D : Test) := (((wires T).filter D).map (spill T)).sum

theorem boundaryLength (q : Duality t F T U) (D : Test) :
    (((wires T).filter D).filter (core (!t)).contains).length = (exposed t D).length := by
  have r : ((core t).map (originKey t)).Perm (core (!t)) := by
    have eq : ((core t).map (originKey t)).mergeSort (· ≤ ·) =
        (core (!t)).mergeSort (· ≤ ·) := by cases t <;> native_decide
    have p := (List.mergeSort_perm ((core t).map (originKey t)) (· ≤ ·)).symm
    rw [eq] at p
    exact p.trans (List.mergeSort_perm _ _)
  have y : ((wires T).filter (core (!t)).contains).Perm (core (!t)) :=
    canonical ((endpoints _).2.2.2.2.2.2.1) q.dual.2 (wiresND q.back)
  have z := ((y.trans r.symm).filter D).length_eq
  rw [List.filter_filter,List.filter_map,List.length_map] at z
  rw [List.filter_filter]
  have comm : (fun a => D a && (core (!t)).contains a) =
      (fun a => (core (!t)).contains a && D a) := by funext;rw [Bool.and_comm]
  rw [← comm]
  exact z

theorem leafCount (q : Duality t F T U) (D : Test) :
    mass (!t) T D + leaves (!t) T D = (exposed t D).length + excess T D := by
  rw [← boundaryLength q D]
  unfold mass leaves excess
  generalize (wires T).filter D = R
  induction R with
  | nil => rfl
  | cons x R ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      List.filter_cons,List.filter_cons]
    by_cases h : x ∈ core (!t)
    · have j := Matching.atBoundary q.dual q.back h (q.balance x)
      by_cases e : degreeAt T x = 1 <;>
        simp [Dual.weight,h,leaf,spill,e] <;> try omega
    simp [Dual.weight,h,leaf,spill];omega

theorem localBalance (q : Duality t F T U) (r : Response t F T D L B)
    {p : Piece} (m : p ∈ B) :
    leaves (!t) T (signal t p.word) ≤ excess T (signal t p.word) + 2 ∧
    (efficient p = true ↔ leaves (!t) T (signal t p.word) = excess T (signal t p.word) + 2) := by
  have k := leafCount q (signal t p.word)
  obtain ⟨_,b,c⟩ := r.pieces _ m
  rw [b.length_eq,c] at k
  have i := (r.estimate.split.valid.1 _ m).cost
  simp only [efficient,beq_iff_eq]
  omega

#print axioms MC.Pieces.leafCount
#print axioms MC.Pieces.localBalance
end MC.Pieces
