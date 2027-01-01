import MixedCatalog
import OddLiftSound
import TripleLiftBuild
import TripleLiftCheck

namespace MC.Side.TripleLift
open OddLift (free odd units goals project lifts)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {a : N} {A H K B : List Val} {x y t : Val}

private theorem failed (s : ∀ t ∈ targets, Build a H t) (f : free ⊆ B)
    (d : ∀ t ∈ H ++ goals, ¬enabled a B t)
    (q : goals.any (fun x => !B.contains x)) : False := by
  have closed {t} (m : Build a H t) : t ∈ B := by
    induction m with
    | base i => exact f i
    | step l r w i j =>
      rename_i u v
      by_cases h : u ^^^ v ∈ B
      · exact h
      exfalso
      apply d _ (List.mem_append.mpr w.symm)
      apply Bool.or_eq_true_iff.mpr
      exact .inl (Bool.and_eq_true_iff.mpr ⟨by simp [h], List.any_eq_true.mpr
        ⟨u,i, List.contains_iff_mem.mpr (by rw [show u ^^^ (u ^^^ v) = v by bv_decide]; exact j)⟩⟩)
    | jump z c e w i =>
      rename_i u v
      by_cases h : v ∈ B
      · exact h
      exfalso
      apply d _ (List.mem_append.mpr w.symm)
      apply Bool.or_eq_true_iff.mpr
      right
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr c,Bool.and_eq_true_iff.mpr
        ⟨by simp [h],List.any_eq_true.mpr ⟨_,i,beq_iff_eq.mpr e⟩⟩⟩
  obtain ⟨t,m,w⟩ := List.any_eq_true.mp q
  exact (by simpa using w : t ∉ B) (closed (s t m))

private theorem rejectSound (s : ∀ t ∈ targets, Build a H t) (f : free ⊆ B)
    (n : Nat) (q : search a (H ++ goals) n B) : False := by
  induction n generalizing B with
  | zero => simp [search] at q
  | succ n ih =>
    rw [search] at q
    split at q
    · exact ih (List.subset_cons_of_subset _ f) q
    rename_i d
    exact failed s f (List.find?_eq_none.mp d) q

private theorem exploreSound (s : ∀ t ∈ targets, Build a H t) (f : free ⊆ B)
    (n : Nat) (q : explore (H ++ goals) n B) : False := by
  induction n generalizing B with
  | zero => simp [explore] at q
  | succ n ih =>
    rw [explore] at q
    split at q
    · exact ih (List.subset_cons_of_subset _ f) q
    rename_i d
    obtain ⟨z,b⟩ := Bool.and_eq_true_iff.mp q
    apply failed s f _ z
    intro t m e
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp
      ((Bool.or_eq_true_iff.mp e).resolve_left (List.find?_eq_none.mp d t m))
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp b _ m)).resolve_left (by rw [u];decide)
    rw [beq_iff_eq.mp l] at h
    exact rejectSound s f 15 h
private theorem unpack (p : (A.map project).Perm K) :
    ∃ L ∈ lifts K, A.Perm L := by
  induction K generalizing A with
  | nil =>
    have z := p.eq_nil
    simp at z
    subst A
    exact ⟨[],by simp [lifts],.nil⟩
  | cons x K ih =>
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp (p.mem_iff.mpr List.mem_cons_self)
    obtain ⟨u,w,rfl⟩ := List.append_of_mem m
    have e : (u ++ v :: w).Perm (v :: (u ++ w)) := List.perm_middle
    obtain ⟨L,j,s⟩ := ih (List.Perm.cons_inv ((e.map project).symm.trans p))
    refine ⟨v::L,List.mem_flatMap.mpr ⟨L,j,?_⟩,e.trans (s.cons v)⟩
    by_cases o : odd v
    · simp [project,o];bv_decide
    simp [project,o]

private theorem unitsBase (m : x ∈ units) : x ∈ base :=
  (show units ⊆ base by decide) m

private theorem goalProject (m : x ∈ targets) : project x = x :=
  (show ∀ t ∈ targets, project t = t by native_decide) _ m

private theorem projectAdd (u v : Val) : project (u ^^^ v) = project u ^^^ project v := by
  unfold project odd
  bv_decide


private theorem descend (p : Build a A t)
    (w : ∀ v ∈ A, project v ∈ units ++ targets ++ H) : Reach H (project t) := by
  have allowed {x : Val} (m : x ∈ targets ∨ x ∈ A) :
      project x ∈ base ∨ project x ∈ targets ∨ project x ∈ H := by
    rcases m with r|r
    · exact .inr (.inl (by rw [goalProject r];exact r))
    rcases List.mem_append.mp (w _ r) with b|b
    · exact (List.mem_append.mp b).imp unitsBase Or.inl
    exact .inr (.inr b)
  induction p with
  | base i =>
    exact .base ((show ∀ v ∈ free, project v ∈ base by native_decide) _ i)
  | step _ _ q i j =>
    rcases allowed q with b|b
    · exact .base b
    rw [projectAdd] at b ⊢
    exact .step i j b
  | @jump u v _ _ e q i =>
    rcases allowed q with b|b
    · exact .base b
    have z : project u ^^^ project v ∈ base := by
      have t : (project u ^^^ project v).extractLsb' 0 4 = 0 := by
        unfold low at e
        unfold project odd
        bv_decide
      exact (show ∀ x : Val, x.extractLsb' 0 4 = 0 → x ∈ base by native_decide) _ t
    have eq : project u ^^^ (project u ^^^ project v) = project v := by
      rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h : Reach H (project u ^^^ (project u ^^^ project v)) :=
      Reach.step i (.base z) (by rw [eq];exact b)
    rwa [eq] at h

/-- The presence of two copies of one active low nibble, separated
    by the fixed odd offset 16, would give an optimal projected family.
    No lift of any such family can meet the original targets. -/
theorem impossible (size : A.length ≤ 6) (need : ∀ t ∈ targets, Build a A t)
    (extra : y ^^^ 16 ∈ A) (even : odd y = false)
    (copy : y ∈ units ∨ y ∈ targets ∨ y ∈ A) : False := by
  obtain ⟨u,w,rfl⟩ := List.append_of_mem extra
  let R := u ++ w
  let H := R.map project
  have perm : (u ++ (y ^^^ 16) :: w).Perm ((y ^^^ 16) :: R) := List.perm_middle
  have bound : H.length ≤ 5 := by
    have z := perm.length_eq
    rw [List.length_cons] at z
    rw [show H.length = R.length from List.length_map _]
    omega
  have keep : y ∈ units ++ targets ++ H := by
    rcases copy with m|m|m
    · exact List.mem_append_left _ (List.mem_append_left _ m)
    · exact List.mem_append_left _ (List.mem_append_right _ m)
    have i := (List.mem_cons.mp (perm.mem_iff.mp m)).resolve_left
      (show y ≠ y ^^^ 16 by bv_decide)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,i,by simp [project,even]⟩)
  have ok (t : Val) (m : t ∈ targets) : Reach H t := by
    rw [← goalProject m]
    apply descend (need t m)
    intro a j
    rcases List.mem_cons.mp (perm.mem_iff.mp j) with rfl|v
    · rw [show project (y ^^^ 16) = y by unfold project odd at *;bv_decide]
      exact keep
    exact List.mem_append_right _ (List.mem_map_of_mem v)
  obtain ⟨K,k,e⟩ := Optimal.optimal bound ok
  obtain ⟨L,j,r⟩ := unpack e
  have pair := perm.trans (r.cons (y ^^^ 16))
  have check := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked K k) L j)
    y ((e.append_left (units ++ targets)).mem_iff.mp keep)
  exact exploreSound (fun t m => (need t m).rename (fun _ v => pair.mem_iff.mp v))
    (List.Subset.refl _) 15 check

end MC.Side.TripleLift
