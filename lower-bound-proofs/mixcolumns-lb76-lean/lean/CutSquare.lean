import CutScale
namespace MC.Cut
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

theorem inList {x : Dict} (a : missingLabel x = 0) : x ∈ labels := by
  unfold missingLabel at a;split at a
  next h => exact List.contains_iff_mem.mp h
  contradiction
theorem allowed {x y : Dict} {b : Bool} (l : x ∈ labels) (r : y ∈ labels) (z : miss b x y = 0) :
    (x,y) ∈ (if b then linksB else linksA) := by
  apply Classical.byContradiction;intro h
  simp [miss,l,r,h] at z

theorem square (h u v w : Dict) :
    1 ≤ missingLabel h + missingLabel u + missingLabel v + missingLabel w +
      miss true h u + miss false v u + miss true v w + miss true h w := by
  apply Nat.le_of_not_gt
  intro not
  have a := inList (x:=h) (by omega)
  have b := inList (x:=u) (by omega)
  have c := inList (x:=v) (by omega)
  have d := inList (x:=w) (by omega)
  exact noSquare _ a _ b (allowed (b:=true) a b (by omega)) _ c
    (allowed (b:=false) c b (by omega)) _ d (allowed (b:=true) c d (by omega))
    (allowed (b:=true) a d (by omega))

theorem limitUp (L R : Dict) : Up (limit L R) := by
  intro l r a b s t
  unfold limit;split
  · exact Nat.zero_le _
  next q =>
    split
    next h =>
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
      have f := beq_iff_eq.mp x
      have g := beq_iff_eq.mp y
      exact (q (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr
        (by calc
          l ||| L = l ||| (a ||| L) := by rw [f]
          _ = L := by rw [← BitVec.or_assoc,s,f]),
        beq_iff_eq.mpr (by calc
          r ||| R = r ||| (b ||| R) := by rw [g]
          _ = R := by rw [← BitVec.or_assoc,t,g])⟩)).elim
    exact Nat.le_refl _

theorem stronger {A : Tile} {b : Bool} {L R : Dict}
    (q : mat A = targetMat b) (nz : ∀ p ∈ A, p.1 ≠ 0) (nd : (A.map Prod.fst).Nodup)
    (v : cover L R A) :
    8 * threshold b + miss b L R ≤ 8*A.length + fine false b L + fine true b R := by
  have u : Up (fineFee b) := by
    intro l r m n s t
    exact Nat.div_le_div_right (Nat.add_le_add (fineMono _ _ _ _ s) (fineMono _ _ _ _ t))
  have z := sound (regularCheck b) u q nz nd v
  unfold fineFee at z
  by_cases c : miss b L R = 0
  · omega
  have a : L ∈ labels ∧ R ∈ labels ∧ miss b L R = 1 := by
    have m : L ∈ labels := by apply Classical.byContradiction;intro e;exact c (by simp [miss,e])
    have n : R ∈ labels := by apply Classical.byContradiction;intro e;exact c (by simp [miss,e])
    have one : miss b L R ≤ 1 := by unfold miss;cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> split <;> decide
    exact ⟨m,n,by omega⟩
  have e := sound (betterCheck L a.1 R a.2.1 b a.2.2) (limitUp L R) q nz nd v
  rw [show limit L R L R = 0 by simp [limit]] at e
  unfold fineFee at e
  omega

theorem extraBound {A : Tile} {L R : Dict}
    (q : mat A = nextBit) (nz : ∀ p ∈ A, p.1 ≠ 0) (nd : (A.map Prod.fst).Nodup)
    (v : cover L R A) : 24 + miss true L R ≤ 8*A.length := by
  have m := sound testHub (fun _ _ _ _ _ _ => Nat.le_refl _) q nz nd v
  by_cases a : L ∈ labels ∧ R ∈ labels
  · have z := stronger (b:=true) q nz nd v
    have x := equalPrices _ a.1 _ a.2
    rw [show threshold true = 7 from rfl] at z;omega
  have o : miss true L R = 0 := by simp [miss,a]
  omega
#print axioms MC.Cut.square
#print axioms MC.Cut.stronger
end MC.Cut
