import Bipolar
import Contact

namespace MC.Bipolar
open MC.Reverse
set_option maxHeartbeats 700000

variable {w : Nat}

/-- Every nonzero difference in one column comes from both a pair
    of cells of that column and a pair of distinct row labels. -/
private theorem scorePair {U : List (BitVec w × BitVec w)}
    {a b : BitVec w × BitVec w} (ma : a ∈ U) (mb : b ∈ U) (e : a.2 = b.2)
    (n : a.1 ^^^ b.1 ≠ 0) :
    a.1 ^^^ b.1 ∈ (allPairs Prod.snd U).map (fun z => z.1.1 ^^^ z.2.1) ∧
    a.1 ^^^ b.1 ∈ (allPairs (fun _ => false) (distinctKeys Prod.fst U)).map
      (fun z => z.1 ^^^ z.2) := by
  have d : a.1 ≠ b.1 := fun h => n (by rw [h,BitVec.xor_self];rfl)
  constructor
  · rcases allCover Prod.snd ma mb e (fun h => d (congrArg Prod.fst h)) with m|m
    · exact List.mem_map.mpr ⟨_,m,rfl⟩
    exact List.mem_map.mpr ⟨_,m,BitVec.xor_comm ..⟩
  rcases allCover (fun _ => false) (mem Prod.fst ma) (mem Prod.fst mb) rfl d with m|m
  · exact List.mem_map.mpr ⟨_,m,rfl⟩
  exact List.mem_map.mpr ⟨_,m,BitVec.xor_comm ..⟩

private theorem allRowPairs (R : List (BitVec w)) :
    2*(allPairs (fun _ => false) R).length ≤ R.length*(R.length-1) := by
  have h := allBound (fun _ => false) R
  cases R with
  | nil => exact Nat.le_trans h (by simp)
  | cons x L =>
    have u : 1 ≤ (distinctKeys (fun _ => false) (x::L)).length :=
      List.length_pos_of_mem (mem (fun _ => false) (List.mem_cons_self (a:=x) (l:=L)))
    exact Nat.le_trans h (Nat.mul_le_mul (by simp only [List.length_cons];omega) (by omega))

/-- For nonzero row labels supplied directly or as differences in one column,
    count extra labels in two ways. The first uses the number of repeated
    columns. The second uses the number of distinct row labels. -/
theorem rowScores (U : List (BitVec w × BitVec w)) :
    ∃ S : List (BitVec w), S.Nodup ∧
    (∀ x : BitVec w, x ∈ S ↔ x ≠ 0 ∧ ((∃ z ∈ U, z.1 = x) ∨
       (∃ a ∈ U, ∃ b ∈ U, a.2 = b.2 ∧ x = a.1 ^^^ b.1))) ∧
    2*S.length ≤ 2*(distinctKeys Prod.fst U).length +
      (U.length - (distinctKeys Prod.snd U).length + 1) *
        (U.length - (distinctKeys Prod.snd U).length) ∧
    2*S.length ≤ 2*(distinctKeys Prod.fst U).length +
      (distinctKeys Prod.fst U).length*((distinctKeys Prod.fst U).length-1) := by
  classical
  let R := distinctKeys Prod.fst U
  let A := R ++ (allPairs Prod.snd U).map (fun z => z.1.1 ^^^ z.2.1)
  let B := R ++ (allPairs (fun _ => false) R).map (fun z => z.1 ^^^ z.2)
  let score := fun x : BitVec w => x ≠ 0 ∧ ((∃ z ∈ U, z.1 = x) ∨
    (∃ a ∈ U, ∃ b ∈ U, a.2 = b.2 ∧ x = a.1 ^^^ b.1))
  have coverBoth (x : BitVec w) (s : score x) : x ∈ A ∧ x ∈ B := by
    obtain ⟨nz,d⟩ := s
    rcases d with ⟨z,m,rfl⟩|⟨a,ma,b,mb,e,rfl⟩
    · exact ⟨List.mem_append_left _ (mem _ m),List.mem_append_left _ (mem _ m)⟩
    obtain ⟨q,r⟩ := scorePair ma mb e (by assumption)
    exact ⟨List.mem_append_right _ q,List.mem_append_right _ r⟩
  let S := (distinctKeys id A).filter (fun x => decide (score x))
  have nd : S.Nodup := (nodup id A).sublist List.filter_sublist
  have eq (x : BitVec w) : x ∈ S ↔ score x := by
    refine ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,fun h => ?_⟩
    exact List.mem_filter.mpr ⟨mem id (coverBoth _ h).1,decide_eq_true h⟩
  refine ⟨S,nd,eq,?_,?_⟩
  · have v : S.length ≤ A.length := subLen nd (fun x h => (coverBoth x ((eq x).mp h)).1)
    unfold A R at v
    rw [List.length_append,List.length_map] at v
    have := allBound Prod.snd U
    omega
  have v : S.length ≤ B.length := subLen nd (fun x h => (coverBoth x ((eq x).mp h)).2)
  unfold B R at v
  rw [List.length_append,List.length_map] at v
  have := allRowPairs (distinctKeys Prod.fst U)
  omega

end MC.Bipolar
