import SideProof
import MixedFamily

namespace MC.Side.Optimal
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {H K R : List Val}

private theorem distinct (l : List Val) (m : l ∈ table) :
    l.Nodup ∧ l.length = 5 ∧ ∀ x ∈ l, x ∉ base ∧ x ∉ targets := by
  exact (show ∀ l ∈ table,
    l.Nodup ∧ l.length = 5 ∧ ∀ x ∈ l, x ∉ base ∧ x ∉ targets by native_decide) l m

private theorem perm {l : List Val} (nd : l.Nodup) (sub : l ⊆ H)
    (n : H.length ≤ l.length) : H.Perm l := by
  induction l generalizing H with
  | nil =>
    have : H = [] := by simpa using n
    rw [this]
  | cons x l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have hx : x ∈ H := sub List.mem_cons_self
    refine (List.perm_cons_erase hx).trans (.cons _ (ih b ?_ ?_))
    · intro y hy
      have ne : y ≠ x := fun e => a (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy))
    · rw [List.length_erase_of_mem hx]
      simp only [List.length_cons] at n
      omega

theorem found (s : Available H K R) (r : recognized K) (n : H.length ≤ 5) :
    ∃ l ∈ table, H.Perm l := by
  obtain ⟨l,m,f⟩ := List.any_eq_true.mp r
  obtain ⟨nd,z,non⟩ := distinct l m
  refine ⟨l,m,perm nd ?_ (by omega)⟩
  intro x hx
  have k := List.contains_iff_mem.mp (List.all_eq_true.mp f x hx)
  cases s.r x k with
  | base b => exact ((non _ hx).1 b).elim
  | step _ _ t => exact t.resolve_left (non _ hx).2

theorem sound (n : H.length ≤ 5) (fuel : Nat) (s : Available H K R) (k : R.length ≤ fuel)
    (a : catalogue fuel K) : ∃ l ∈ table, H.Perm l := by
  induction fuel using Nat.strongRecOn generalizing K R with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      rw [catalogue,s.finish k] at a
      exact found s (by simpa using a) n
    | succ d =>
      cases d with
      | zero =>
        rw [catalogue] at a
        obtain ⟨C,t,x,y,w,f⟩ := askPair s a
        have g : double K (fun _ => true) t := by simp [double]
        rcases branch s w f g with ⟨K',R',s',d,q⟩|⟨K',R',s',d,q⟩
        · exact ih 0 (by omega) s' (by omega) q
        omega
      | succ d =>
        rw [catalogue] at a
        obtain ⟨C,t,x,y,w,f⟩ := askPair s a
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp f
        rcases branch s w u v with ⟨K',R',s',a',q⟩|⟨K',R',s',a',q⟩
        · exact ih (d+1) (by omega) s' (by omega) q
        exact ih d (by omega) s' (by omega) q

theorem optimalOfScan (cert : catalogue 5 known = true) (n : H.length ≤ 5)
    (w : ∀ t ∈ targets, Reach H t) : ∃ l ∈ table, H.Perm l :=
  sound n 5 (initial w) n cert

#print axioms optimalOfScan
end MC.Side.Optimal
