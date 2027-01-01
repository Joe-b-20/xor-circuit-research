import MixedCatalog
import EvenLiftCheck
import OddLiftSound

namespace MC.Side.EvenLift
open OddLift (units goals lifts search project odd)

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

inductive Build (Z : Val) (H : List Val) : Val → Prop
  | base {x} : x ∈ free Z → Build Z H x
  | step {x y} : Build Z H x → Build Z H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) →
    Build Z H (x ^^^ y)

variable {Z : Val} {A H K B : List Val} {x y t : Val}

theorem Build.rename (p : Build Z A t) (s : A ⊆ H) : Build Z H t := by
  induction p with
  | base m => exact .base m
  | step _ _ m a b => exact .step a b (m.imp_right fun v => s v)

theorem Build.mem (p : Build Z A t) : t ∈ free Z ∨ t ∈ targets ∨ t ∈ A := by
  cases p with
  | base m => exact .inl m
  | step _ _ m => exact .inr m

private theorem rejectSound (s : ∀ t ∈ targets, Build Z H t) (f : free Z ⊆ B)
    (n : Nat) (q : search (H ++ goals) n B) : False := by
  induction n generalizing B with
  | zero => simp [search] at q
  | succ n ih =>
    rw [search] at q
    split at q
    · exact ih (List.subset_cons_of_subset _ f) q
    rename_i d
    have closed {t} (m : Build Z H t) : t ∈ B := by
      induction m with
      | base i => exact f i
      | step l r w a b =>
        rename_i u v
        by_cases h : u ^^^ v ∈ B
        · exact h
        exfalso
        apply List.find?_eq_none.mp d _ (List.mem_append.mpr w.symm)
        exact Bool.and_eq_true_iff.mpr ⟨by simp [h], List.any_eq_true.mpr
          ⟨u,a, List.contains_iff_mem.mpr (by rw [show u ^^^ (u ^^^ v) = v by bv_decide]; exact b)⟩⟩
    obtain ⟨t,m,w⟩ := List.any_eq_true.mp q
    exact (by simpa using w : t ∉ B) (closed (s t m))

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

private theorem descend (valid : Z ∈ offsets) (p : Build Z A t)
    (w : ∀ a ∈ A, project a ∈ units ++ targets ++ H) : Reach H (project t) := by
  induction p with
  | base i =>
    exact .base ((show ∀ e ∈ offsets, ∀ v ∈ free e, project v ∈ base by native_decide) _ valid _ i)
  | step _ _ q a b =>
    rename_i u v
    rw [projectAdd]
    rcases q with j|j
    · apply Reach.step a b
      rw [←projectAdd,goalProject j]
      exact .inl j
    have e := w _ j
    rw [projectAdd] at e
    rcases List.mem_append.mp e with k|k
    · rcases List.mem_append.mp k with d|d
      · exact .base (unitsBase d)
      exact .step a b (.inl d)
    exact .step a b (.inr k)

/-- The presence of two copies of one active low nibble, separated
    by the fixed odd offset 16, would give an optimal projected family.
    No lift of any such family can meet the original targets, even with
    one additional even offset available. -/
theorem impossible (valid : Z ∈ offsets) (size : A.length ≤ 6) (need : ∀ t ∈ targets, Build Z A t)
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
    apply descend valid (need t m)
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
  have no := List.all_eq_true.mp check _ valid
  exact rejectSound (fun t m => (need t m).rename (fun _ v => pair.mem_iff.mp v))
    (List.Subset.refl _) 15 no

end MC.Side.EvenLift
