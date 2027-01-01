import PieceSearch

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {A V : Pool} {n goal : Nat}

def Separate (a b : Item) := a ≠ b ∧ compatible a b = true
def Ranked (V : Pool) := V.Pairwise fun a b => prior a b = true
def credit (A : Pool) := (A.map Prod.snd).sum

theorem ranked (t : Bool) : Ranked (pool t) := by
  apply List.sorted_mergeSort
  · intro a b c h k
    simp only [prior,decide_eq_true_eq] at *;omega
  intro a b
  simp [prior];omega

theorem limit {k : Nat} (m : ∀ a ∈ A, a.2 ≤ k) :
    credit A ≤ A.length*k := by
  induction A with
  | nil => simp [credit]
  | cons a A ih =>
    have x := m _ List.mem_cons_self
    specialize ih (fun _ l => m _ (List.mem_cons_of_mem _ l))
    rw [List.length_cons,Nat.succ_mul,show credit (a::A) = a.2+credit A by simp [credit]];omega

/-- Unlisted items can still be used, with zero credit. -/
theorem finds {A V : Pool} {n goal : Nat} (r : Ranked V) (p : A.Pairwise Separate)
    (m : ∀ a ∈ A, 0 < a.2 → a ∈ V) (h : A.length ≤ n) (s : goal ≤ credit A) :
    possible n goal V = true := by
  rw [possible.eq_def]
  by_cases g : goal = 0
  · simp [g]
  rw [if_neg (by simpa using g : ¬(goal == 0) = true)]
  cases he : V with
  | nil =>
    rw [he] at m
    have l : credit A ≤ A.length*0 := limit (by
      intro a i
      exact Nat.le_of_not_gt (fun e => List.not_mem_nil (m a i e)))
    simp at l;omega
  | cons x xs =>
    rw [he] at r m
    obtain ⟨u,b⟩ := List.pairwise_cons.mp r
    have w : credit A ≤ A.length*x.2 := limit (by
      intro a i
      by_cases e : 0 < a.2
      · rcases List.mem_cons.mp (m a i e) with rfl|l
        · exact Nat.le_refl _
        exact of_decide_eq_true (u _ l)
      omega)
    have k := Nat.mul_le_mul_right x.2 h
    simp only [if_neg (by omega : ¬ n*x.2 < goal),Bool.or_eq_true]
    by_cases l : x ∈ A
    · right
      have e := List.perm_cons_erase l
      have sym : ∀ {a b}, Separate a b → Separate b a := by
        intro a b j
        exact ⟨j.1.symm,by rw [compatible,BitVec.and_comm];exact j.2⟩
      have q := (List.pairwise_cons.mp ((e.pairwise_iff sym).mp p)).1
      have eq : credit A = x.2 + credit (A.erase x) := by
        simpa [credit] using (e.map Prod.snd).sum_nat
      exact finds (V := xs.filter (compatible x)) (b.filter _) (p.erase _) (by
        intro a i o
        obtain ⟨d,f⟩ := q a i
        exact List.mem_filter.mpr ⟨(List.mem_cons.mp (m _ (List.mem_of_mem_erase i) o)).resolve_left
          d.symm,f⟩) (by rw [List.length_erase_of_mem l];omega) (by omega)
    left
    exact finds (V := xs) b p (fun a i o =>
      (List.mem_cons.mp (m a i o)).resolve_left (fun e => l (e ▸ i))) h s
termination_by V.length
decreasing_by
  all_goals simp_wf;rw [he,List.length_cons]
  all_goals first | omega | (have := List.length_filter_le (compatible x) xs;omega)

#print axioms MC.Pieces.finds
end MC.Pieces
