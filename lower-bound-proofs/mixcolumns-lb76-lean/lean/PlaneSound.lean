import PlaneScan
namespace MC.Side.PlaneScan
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {S R : List Low} {K A H J : List Val} {x y t : Val}

private theorem noTriple : (base ++ targets).all (fun u => (base ++ targets).all (fun v =>
    decide (u = 0 ∨ v = 0 ∨ u ^^^ v ∉ targets))) = true := by native_decide
private theorem init_ok : ∀ x : Val, init x = true ↔ x ∈ base := by native_decide
theorem common_ok : ∀ x : Val, common x = true ↔ x ∈ pool := by native_decide
private theorem soon_ok : ∀ x ∈ base, ∀ y ∈ base, soon (x ^^^ y) = true := by native_decide
private theorem can_ok (p : x ∈ base ++ A) (q : y ∈ base ++ A) : can A (x ^^^ y) := by
  rw [can,Bool.or_eq_true,List.any_eq_true]
  rcases List.mem_append.mp p with a|a <;> rcases List.mem_append.mp q with b|b
  · exact .inl (soon_ok _ a _ b)
  · exact .inr ⟨y,b,by rw [show x ^^^ y ^^^ y = x by bv_decide,(init_ok _).mpr a];rfl⟩
  · exact .inr ⟨x,a,by rw [show x ^^^ y ^^^ x = y by bv_decide,(init_ok _).mpr b];rfl⟩
  · exact .inr ⟨x,a,by rw [show x ^^^ y ^^^ x = y by bv_decide,List.contains_iff_mem.mpr b];simp⟩

theorem span_ok (a : spans S) : (0 : Low) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S := by
  simpa [spans,List.all_eq_true] using a

theorem block_ok (a : spans R) (b : block S R (targets ++ H)) (s : Solvable S H) : False := by
  let A := reached R (targets ++ H)
  obtain ⟨⟨n,r⟩,e⟩ := (Bool.and_eq_true_iff.mp b).imp_left Bool.and_eq_true_iff.mp
  obtain ⟨z,u⟩ := span_ok a
  have l {x : Val} (m : x ∈ targets ++ H) : x ∈ A ∨ (low x ∉ R ∧ ¬can A x) := by
    simpa [A] using List.all_eq_true.mp e x m
  have sub : targets ⊆ base ++ A := by
    apply s R _ z u (fun _ m => List.mem_append_left _ m)
    · intro x m h
      have v := List.all_eq_true.mp r x m
      simp [h] at v
      exact v
    · intro x m h
      exact List.mem_append_right _ ((l m).resolve_right fun v => v.1 h)
    · intro x m y j k
      exact List.mem_append_right _ ((l k).resolve_right fun v => v.2 (can_ok m j))
  have eq : targets.all A.contains := by
    apply List.all_eq_true.mpr
    intro x m
    exact List.contains_iff_mem.mpr ((List.mem_append.mp (sub m)).resolve_left
      ((show ∀ x ∈ targets, x ∉ base by native_decide) _ m))
  change (!targets.all A.contains) = true at n
  simp [eq] at n

theorem solvableEquiv (s : Solvable S H) (e : ∀ x, x ∈ H ↔ x ∈ J) : Solvable S J := by
  intro R A z add b ins mix step
  apply s R _ z add b ins
  · intro x m
    apply mix
    simpa [e] using m
  intro x u y v m
  apply step x u y v
  simpa [e] using m

/-- An unsupported target outside the plane forces at least one new helper. -/
theorem required (s : Solvable S H) (a : spans S) (d : t ∈ targets) (l : low t ∉ S) :
    ∃ x ∈ H, x ∉ pool ∧ t ^^^ x ∈ pool ++ H := by
  apply Classical.byContradiction
  intro no
  let A := (pool ++ H).filter (fun x => x != t)
  have absent : t ∉ A := by simp [A]
  have k : t ∉ base := (show ∀ t ∈ targets, t ∉ base by native_decide) t d
  have add {x : Val} (m : x ∈ targets ++ H) (n : x ≠ t) : x ∈ A := by
    simp [A,pool,n]
    simp at m;exact .inr m
  obtain ⟨z,u⟩ := span_ok a
  have p : targets ⊆ A := by
    apply s S _ z u _ (fun _ _ => id)
    · intro x m h
      exact add m (fun e => l (e ▸ h))
    · intro x m y j h
      apply add h
      intro eq
      obtain ⟨w,v⟩ := List.mem_filter.mp m
      obtain ⟨r,c⟩ := List.mem_filter.mp j
      by_cases b : x ∈ pool
      · by_cases f : y ∈ pool
        · have q := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp noTriple _ b) _ f)
          rcases q with rfl|rfl|e
          · exact (bne_iff_ne.mp c) (by simpa using eq)
          · exact (bne_iff_ne.mp v) (by simpa using eq)
          exact e (eq ▸ d)
        exact no ⟨y,(List.mem_append.mp r).resolve_left f,f,by rwa [show t ^^^ y = x by bv_decide]⟩
      exact no ⟨x,(List.mem_append.mp w).resolve_left b,b,by rwa [show t ^^^ x = y by bv_decide]⟩
    · intro x m
      exact List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ m),
        bne_iff_ne.mpr fun e => k (e ▸ m)⟩
  exact absent (p d)
end MC.Side.PlaneScan
