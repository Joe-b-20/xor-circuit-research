import PieceFlags
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
variable {t : Bool} {W A B : Word}

def gen (t : Bool) (x : Mask) := pair x (coord t x)

theorem coordZero (t : Bool) : coord t 0 = 0 := by
  have r := coordPlus t 0 0
  have eq : (0 : Mask) ^^^ 0 = 0 := by decide
  rw [eq] at r;bv_decide

theorem genPlus (t : Bool) (a b : Mask) :
    gen t (a ^^^ b) = gen t a ^^^ gen t b := by
  unfold gen pair
  rw [coordPlus,BitVec.xor_append]

/-- All sums of at most k different entries by index. -/
def options : List Flag → Nat → List Flag
  | [],_ => [0]
  | _::_,0 => [0]
  | x::xs,k+1 => options xs (k+1) ++ (options xs k).map (x ^^^ ·)

theorem fromSmall (t : Bool) (d : B.Nodup) (n : A.Nodup) (s : A ⊆ B)
    {k : Nat} (l : A.length ≤ k) : gen t (xx A) ∈ options (B.map (gen t)) k := by
  have q := canonical n s d
  rw [← xx_perm q]
  rw [← q.length_eq] at l
  have aux {U V : Word} (e : U.Sublist V) {r : Nat} (h : U.length ≤ r) :
      gen t (xx U) ∈ options (V.map (gen t)) r := by
    induction e generalizing r with
    | slnil =>
      have b : gen t 0 = 0 := by rw [gen,coordZero];rfl
      change gen t 0 ∈ options [] r
      rw [b,options];exact List.mem_cons_self
    | @cons u v a p ih =>
      cases r with
      | zero =>
        have f := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
        subst u
        have b : gen t 0 = 0 := by rw [gen,coordZero];rfl
        change gen t 0 ∈ options (_::_) 0
        rw [b,options];exact List.mem_cons_self
      | succ r =>
        rw [List.map_cons,options];exact List.mem_append_left _ (ih h)
    | @cons₂ u v a p ih =>
      cases r with
      | zero => simp at h
      | succ r =>
        change gen t (a ^^^ xx u) ∈ _
        rw [genPlus,List.map_cons,options]
        exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih (by simpa using h),rfl⟩)
  exact aux List.filter_sublist l

def raw (t : Bool) (k : Nat) :=
  options (inputs.map (gen t)) k ++ options ((rows t).map (gen t)) k

theorem rawHit (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) {k : Nat}
    (l : W.length ≤ 2*k) : code t W ∈ raw t k := by
  let X := W.filter inputs.contains
  let Y := W.filter fun x => !inputs.contains x
  have d : (X++Y).Perm W := List.filter_append_perm _ _
  have h := List.nodup_append.mp (d.nodup_iff.mpr n)
  have e := d.length_eq
  rw [List.length_append] at e
  rw [← xx_perm d,sumAppend] at z
  have q : xx X = xx Y := by bv_decide
  have a : X ⊆ inputs := fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have b : ∀ x ∈ Y, inputs.contains x = false := fun _ m =>
    by simpa using (List.mem_filter.mp m).2
  have f : Y ⊆ rows t := by
    intro x m
    have j : x ∈ inputs ++ rows t := s (List.mem_filter.mp m).1
    exact (List.mem_append.mp j).resolve_left
      (fun i => Bool.false_ne_true ((b x m).symm.trans (List.contains_iff_mem.mpr i)))
  have cx (U : Word) (i : U ⊆ inputs) : code t U = pair (xx U) 0 := by
    induction U with
    | nil => rfl
    | cons x U ih =>
      obtain ⟨m,r⟩ := List.cons_subset.mp i
      change mark t x ^^^ code t U = pair (x ^^^ xx U) 0
      rw [mark,if_pos (List.contains_iff_mem.mpr m),ih r]
      unfold pair;bv_decide
  have cy (U : Word) (i : ∀ x ∈ U, inputs.contains x = false) :
      code t U = pair 0 (coord t (xx U)) := by
    induction U with
    | nil => change _ = pair 0 (coord t 0); rw [coordZero];rfl
    | cons x U ih =>
      change mark t x ^^^ code t U = pair 0 (coord t (x ^^^ xx U))
      rw [mark,if_neg (by rw [i x List.mem_cons_self];decide),coordPlus,
        ih (fun _ m => i _ (List.mem_cons_of_mem _ m))]
      unfold pair;bv_decide
  have r : code t W = gen t (xx X) := by
    rw [← codePerm t d,codeAppend,cx X a,cy Y b,← q]
    unfold gen pair;bv_decide
  rw [r,raw,List.mem_append]
  by_cases j : X.length ≤ k
  · exact .inl (fromSmall t (by native_decide) h.1 a j)
  rw [q]
  exact .inr (fromSmall t (by cases t <;> native_decide) h.2.1 f (by omega))

#print axioms MC.Pieces.rawHit
end MC.Pieces
