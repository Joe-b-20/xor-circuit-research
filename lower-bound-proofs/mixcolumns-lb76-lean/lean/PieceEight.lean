import PieceFamily
import PieceCheck
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {t : Bool} {R : Family}

theorem eight (v : Free t R) : R.length ≤ 8 := by
  apply Nat.le_of_not_gt
  intro h
  have q := (v.first 9).check (by rw [List.length_take];omega)
  rw [impossible] at q
  contradiction

def layers (t : Bool) : Family :=
  (List.range 8).map fun j => ([0,1,2,3] : List Nat).flatMap fun i =>
    [unit (8*i+j), (rows t)[8*i+j]?.getD 0]

theorem attains (t : Bool) :
    Free t (layers t) ∧ (layers t).length = 8 ∧ (layers t).flatten.length = 64 := by
  have q : (layers t).flatten.Nodup ∧
      ((layers t).flatten.all (core t).contains) = true ∧
      ((layers t).all (fun V => xx V == 0 && 0 < V.length)) = true ∧
      (layers t).length = 8 ∧ (layers t).flatten.length = 64 := by
    cases t <;> native_decide
  refine ⟨⟨q.1,fun x i => List.contains_iff_mem.mp (List.all_eq_true.mp q.2.1 x i),?_⟩,q.2.2.2⟩
  intro W i
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using
    List.all_eq_true.mp q.2.2.1 W i

theorem Free.zero (v : Free t R) : xx R.flatten = 0 := by
  induction R with
  | nil => rfl
  | cons W R ih =>
    rw [List.flatten_cons,sumAppend,(v.good W List.mem_cons_self).1,ih v.head.2.2.2]
    decide

theorem Free.join {S : Family} (v : Free t R) (d : Free t S)
    (n : (R.flatten ++ S.flatten).Nodup) : Free t (R++S) := by
  constructor
  · rwa [List.flatten_append]
  · rw [List.flatten_append];exact List.append_subset.mpr ⟨v.sub,d.sub⟩
  intro x i
  exact (List.mem_append.mp i).elim (v.good x) (d.good x)

theorem seven (v : Free t R) (l : R.flatten.length < 64) : R.length ≤ 7 := by
  have nd : (core t).Nodup := by cases t <;> native_decide
  let Y := (core t).filter fun x => !R.flatten.contains x
  have q : (R.flatten ++ Y).Perm (core t) :=
    ((canonical v.nd v.sub nd).symm.append_right _).trans (List.filter_append_perm _ _)
  have m := q.length_eq
  rw [List.length_append,(flagTest t).2.1] at m
  have z : xx (core t) = 0 := by cases t <;> native_decide
  rw [← xx_perm q,sumAppend,v.zero] at z
  have y : xx Y = 0 := by bv_decide
  have d : Free t [Y] := by
    constructor
    · simpa using (List.nodup_append.mp (q.nodup_iff.mpr nd)).2.1
    · simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
      exact fun _ i => (List.mem_filter.mp i).1
    simpa using (show xx Y = 0 ∧ 0 < Y.length from ⟨y,by omega⟩)
  have r := eight (v.join d (by simpa using (q.nodup_iff.mpr nd)))
  rw [List.length_append,List.length_singleton] at r
  omega

#print axioms MC.Pieces.eight
#print axioms MC.Pieces.seven
#print axioms MC.Pieces.attains
end MC.Pieces
