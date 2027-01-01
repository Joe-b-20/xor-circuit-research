import DualDistance
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {t : Bool} {F T : List Gate} {U H : Word}

noncomputable def repeated (t : Bool) (F : List Gate) :=
  (helpers t F).filter fun h => decide (2 ≤ rCount t F h)

/-- Only the list of repeated masks is needed on the source side of these tests. -/
structure Profile (t : Bool) (H : Word) (T : List Gate) (L : List Choice3) : Prop where
  covers : L.map Prod.fst = H
  distinct : H.Nodup
  row : ∀ w ∈ L, w.2.1 ∈ bucket t w.1 ∧ w.2.2 ∈ bucket t w.1 ∧
    w.2.1 ≠ w.2.2 ∧ mass (!t) T (check t w) = 4
  apart : ∀ w ∈ L, ∀ u ∈ L, w.1 ≠ u.1 →
    let d := mass (!t) T (diff (check t w) (check t u))
    d = 8 ∨ (d = 6 ∧ w.1 ^^^ u.1 ∈ pairs (core t))
  own : ∀ w ∈ L, ∀ D : Test, (∀ x, check t w x = true →
    (∀ u ∈ L, check t u x = true → u.1 = w.1) → D x = true) → 2 ≤ mass (!t) T D
  span : ∀ S : List Choice3, S ⊆ L → (S.map Prod.fst).Nodup →
    2*S.length ≤ mass (!t) T (combine t S)

private theorem chooseRows (p : Duality t F T U) (s : H ⊆ repeated t F) :
    ∃ L : List Choice3, L.map Prod.fst = H ∧ ∀ w ∈ L, Valid t F w := by
  induction H with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons h H ih =>
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    obtain ⟨i,j⟩ := List.mem_filter.mp m
    obtain ⟨A,B,a⟩ := select p i (of_decide_eq_true j)
    obtain ⟨L,r,k⟩ := ih u
    refine ⟨(h,A,B)::L,by rw [List.map_cons,r],?_⟩
    intro w f
    rcases List.mem_cons.mp f with rfl|g
    · exact a
    exact k w g

theorem profiles (p : Duality t F T U) : ∃ L, Profile t (repeated t F) T L := by
  obtain ⟨L,r,k⟩ := chooseRows p (List.Subset.refl _)
  refine ⟨L,r,((ndOdd p.fr).filter _).filter _,?_,?_,?_,?_⟩
  · intro w m
    have a := k w m
    unfold Valid at a
    refine ⟨a.first,a.last,?_,a.bill p⟩
    intro eq
    have b := a.bill p
    have v : test2 t w.2.1 w.2.2 = fun _ => false := by funext x;simp [test2,eq]
    rw [p.bill,v,List.filter_eq_nil_iff.mpr (by simp)] at b
    exact (by decide : ¬ ([] : Word).length = 4) b
  · intro w i u j n
    exact distance p (k w i) (k u j) n
  · intro w i D f
    apply exclusiveMass p (k _ i)
    intro z a
    exact f z a.1 (fun _ j o => a.2 _ _ _ (k _ j) o)
  · intro S i n
    exact expansion p S n (fun _ m => k _ (i m))
#print axioms MC.Dual.profiles
end MC.Dual
