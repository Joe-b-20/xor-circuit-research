import LowFast
import SeparationResult
namespace MC.MixedCheck
set_option maxHeartbeats 3000000
theorem cert (a b z : V) :
    ∃ O : List V, (∃ x ∈ goals, x ∈ O) ∧
    ∀ t ∈ O, odd t ∧ t ≠ z ∧ t ∉ seeds ∧
      ∀ x ∈ seeds ++ (a :: b :: goals), ∀ y ∈ seeds ++ (a :: b :: goals),
        x ∉ O → y ∉ O → x ^^^ y ≠ t := by
  let T := a :: b :: goals
  rcases Bool.or_eq_true_iff.mp (result a b) with k|k
  · have ne : ∃ t ∈ tight a b, t ≠ z := by
      apply Classical.byContradiction
      intro n
      have r : tight a b ⊆ [z] := fun t h => List.mem_singleton.mpr
        (Classical.byContradiction (fun d => n ⟨t,h,d⟩))
      have := MC.Reverse.subLen (show (tight a b).Nodup by unfold tight; exact (show goals.Nodup by decide).filter _) r
      have w : 2 ≤ (tight a b).length := of_decide_eq_true k
      simp at this; omega
    obtain ⟨t,m,e⟩ := ne
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    refine ⟨[t],⟨t,u,by simp⟩,?_⟩
    intro r j
    rw [List.mem_singleton.mp j]
    have f : ∀ t ∈ goals, odd t ∧ t ∉ seeds ∧
        ∀ x ∈ seeds ++ goals, ∀ y ∈ seeds ++ goals, x ≠ t → y ≠ t → x ^^^ y ≠ t :=
      by native_decide
    obtain ⟨s,o,h⟩ := f t u
    refine ⟨s,e,o,?_⟩
    intro x l y g nx ny eq
    have out : t ^^^ a ∉ seeds ++ T ∧ t ^^^ b ∉ seeds ++ T := by simpa [T] using v
    have z1 : x ≠ a := fun c => out.1 (by rw [show t ^^^ a = y by bv_decide]; exact g)
    have z2 : x ≠ b := fun c => out.2 (by rw [show t ^^^ b = y by bv_decide]; exact g)
    have z3 : y ≠ a := fun c => out.1 (by rw [show t ^^^ a = x by bv_decide]; exact l)
    have z4 : y ≠ b := fun c => out.2 (by rw [show t ^^^ b = x by bv_decide]; exact l)
    exact h x (by simpa [z1,z2] using l) y (by simpa [z3,z4] using g)
      (by simpa using nx) (by simpa using ny) eq
  let w := if z ∈ T then z else (0 : V)
  have mw : w ∈ 0 :: T := by unfold w;split <;> simp_all
  let O := obstruction T w
  obtain ⟨j,h⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp k w mw)
  obtain ⟨x,u,r⟩ := List.any_eq_true.mp j
  refine ⟨O,⟨x,u,List.contains_iff_mem.mp r⟩,?_⟩
  intro t m
  have facts := List.all_eq_true.mp h t m
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at facts
  have sub : O ⊆ T := by
    have v (n : Nat) (A : List V) : Nat.repeat (prune (seeds ++ T)) n A ⊆ A := by
      induction n generalizing A with
      | zero => exact List.Subset.refl _
      | succ n ih =>
        rw [Nat.repeat]
        exact List.Subset.trans (fun _ h => (List.mem_filter.mp h).1) (ih _)
    exact List.Subset.trans (v 6 _) (fun _ h => (List.mem_filter.mp h).1)
  have ne : t ≠ z := by intro eq; subst z; exact facts.1.1.2 (by simp [w,sub m])
  refine ⟨facts.1.1.1,ne,by simpa using facts.1.2,?_⟩
  intro x hx y hy nx ny e
  have f : found ((seeds ++ T).filter fun x => !O.contains x) t := by
    apply List.any_eq_true.mpr
    refine ⟨x,List.mem_filter.mpr ⟨hx,by simpa using nx⟩,?_⟩
    rw [show t ^^^ x = y by bv_decide]
    exact List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hy,by simpa using ny⟩)
  exact Bool.false_ne_true (facts.2.symm.trans f)
end MC.MixedCheck
