import RootReplay
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Sharing
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {F : List Gate}

/-- A cancellation means a gate with two visible operands and a quiet result. -/
def cancels (g : Gate) := quiet (val g) && !quiet g.1

private theorem avoid (no : F.all (fun g => !cancels g)) (D : Word) (z : ∀ k ∈ D, k = 0) :
    safe F D ∧ debt F D = 0 := by
  induction F generalizing D with
  | nil => exact ⟨by trivial,rfl⟩
  | cons g F ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp no
    have keep : ∀ x ∈ requests g D, x = 0 := by
      unfold requests
      by_cases q : quiet (val g)
      · rw [if_pos q]
        have t : quiet g.1 := by simpa [cancels,q] using a
        intro x m
        rcases List.mem_cons.mp m with rfl|m
        · exact (keyZero _).mp t
        exact z _ m
      rw [if_neg q];exact z
    obtain ⟨u,v⟩ := ih b _ keep
    have s : key (val g) ∈ D → quiet (val g) := fun m => (keyZero _).mpr (z _ m)
    rw [safe,debt,v]
    refine ⟨⟨u,?_⟩,?_⟩
    · intro t m; simp [charged,s m] at t
    by_cases m : key (val g) ∈ D
    · simp [Seventh.incoming,s m]
    simp [m]

theorem noExit82 (ok : Computes F) (no : F.all (fun g => !cancels g)) :
    34 + visible F ≤ F.length ∧ 82 + over F ≤ F.length := by
  obtain ⟨a,b⟩ := avoid no [] (by simp)
  have := replayPrice ok a
  have := strongPrice82 ok a
  omega

theorem witnessAccounting :
    visible MC.witness = 51 ∧ over MC.witness = 0 ∧
    MC.witness.all (fun g => !cancels g) ∧ lateEntries MC.witness = 1 ∧
    debt MC.witness [] = 0 ∧ 34 + visible MC.witness + 3 = MC.witness.length := by
  native_decide

theorem liftAccounting :
    visible lift34 = 48 ∧ over lift34 = 0 ∧
    lift34.all (fun g => !cancels g) ∧ lateEntries lift34 = 0 ∧ debt lift34 [] = 0 := by
  native_decide

end MC.Cut.Strip.Fold.Triad.Exterior
