import JointPrice
import JointError
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2700000
set_option maxRecDepth 7200
variable {I J : Word} {B : Board} {D Q : List Gate} {j : Nat} {x : Mask}

def shear (j i : Nat) (x y : Mask) :=
  if (residue j y).getLsbD i then y ^^^ x else y

theorem linShear (s : special j) (i : Nat) (x : Mask) : Linear (shear j i x) := by
  intro a b
  unfold shear
  rw [resAdd j s,BitVec.getLsbD_xor]
  cases (residue j a).getLsbD i <;> cases (residue j b).getLsbD i <;> simp <;> bv_decide

theorem keepRows (s : special j) (i : Nat) (x : Mask) :
    changeBasis (shear j i x) (col j) = col j := by
  have all : (primary (col j)).all (fun y => y != 0) := by
    rcases s with rfl|rfl <;> native_decide
  suffices ∀ A : Board, primary A ⊆ primary (col j) → changeBasis (shear j i x) A = A from
    this _ (List.Subset.refl _)
  intro A
  induction A with
  | nil => intro; rfl
  | cons p A ih =>
    intro u
    obtain ⟨v,t⟩ := List.cons_subset.mp u
    have k : shear j i x p.1 = p.1 := by simp [shear,exactRows j s _ v]
    have h := ih t
    unfold changeBasis at *
    rw [List.filter_cons, k,if_pos (List.all_eq_true.mp all _ v),List.map_cons,h,k]

theorem allowed (s : special j) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (m : x ∈ J) : residue j x = 0 ∨ x &&& stripe j = 0 := by
  rcases q x m with u|v
  · by_cases h : nib j x = 0
    · right
      have e := extract _ (here s) x 0 (h.trans (nib0 j).symm)
      simpa using e
    exact .inl (pureResidue _ _ (p x u _ (here s) h) s)
  exact .inr (by rw [← (freeAt s).2.1];exact v)

theorem permitted (s : special j) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (h : x &&& stripe j = 0) (i : Nat) : Permits I (J.map (shear j i x)) j := by
  intro z t
  obtain ⟨y,v,rfl⟩ := List.mem_map.mp t
  rcases allowed s p q v with a|a
  · rw [show shear j i x y = y by simp [shear,a]]
    exact q y v
  right
  rw [(freeAt s).2.1]
  unfold shear;split
  · bv_decide
  exact a

theorem bitOne {y : Mask} (v : y ≠ 0) : ∃ i : Nat, y.getLsbD i = true := by
  apply Classical.byContradiction
  intro u
  apply v
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have e : y.getLsbD i = false := Bool.eq_false_iff.mpr (fun w => u ⟨_,w⟩)
  simp [e]

/-- Every independent discrepancy among the actual source terms consumes
one unit of slack. Neither the choices of the sources nor the right-hand
labels are fixed a priori. The right program is unchanged by each pivot. -/
theorem eliminate {J : Word} {B : Board} (s : special j) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (b : Factor J (side (col j)) (col j) B D) :
    ∃ W : Word, (∀ y ∈ primary B, residue j y ∈ sums W) ∧
      14 + W.length ≤ L Kind.first (book j I) + D.length + B.length := by
  by_cases bad : ∃ x ∈ primary B, residue j x ≠ 0
  · obtain ⟨x,m,v⟩ := bad
    obtain ⟨i,t⟩ := bitOne v
    have z : shear j i x x = 0 := by simp [shear,t]
    have n := shorter m z
    have c := changeFactor (linShear s i x) b
    rw [keepRows s] at c
    have k := (allowed s p q (b.src m)).resolve_left v
    obtain ⟨W,u,r⟩ := eliminate s p (permitted s p q k i) c
    refine ⟨residue j x :: W,?_,by rw [List.length_cons];omega⟩
    intro y a
    have l : residue j (shear j i x y) ∈ sums W := by
      by_cases e : shear j i x y = 0
      · rw [e,show residue j (0:Mask) = 0 from lin0 (show Linear (residue j) from resAdd j s)]
        exact Innovations.zero _
      apply u
      obtain ⟨w,o,rfl⟩ := List.mem_map.mp a
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨o,bne_iff_ne.mpr e⟩,rfl⟩,rfl⟩
    unfold shear at l
    split at l
    · rw [resAdd j s] at l
      refine List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,l,?_⟩))
      bv_decide
    exact List.mem_append.mpr (.inl l)
  refine ⟨[],?_,boardPrice s p q b⟩
  intro y a
  have e : residue j y = 0 := Classical.byContradiction (fun v => bad ⟨y,a,v⟩)
  rw [e];exact Innovations.zero _
termination_by B.length
decreasing_by exact n
#print axioms MC.Cut.Strip.Joint.eliminate
end MC.Cut.Strip.Joint
