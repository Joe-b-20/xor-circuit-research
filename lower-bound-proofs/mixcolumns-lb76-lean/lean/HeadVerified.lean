import HeadProof
namespace MC.Head

/-- Eight rotation representatives for a diagonal basis. -/
theorem certified : ∀ D ∈ reps, check D := by native_decide

theorem lower (D : List Val) (m : D ∈ reps) (H : List Val)
    (w : ∀ t ∈ D ++ fixed, Reach (D ++ fixed) H t) : 6 ≤ H.length :=
  lowerOfScan certified D m H w

#print axioms lower
end MC.Head
