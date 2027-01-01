import Contact

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover

/-- With three helpers left, each odd helper can claim at most two
    rows and each even helper at most one. An opposite-parity pair
    can supply just its XOR, in either order. -/
theorem paritySeven (P : BitVec 12 → Bool) (claimed : BitVec 12 → List (BitVec 12))
    {L T : List (BitVec 12)} (len : L.length = 3) (nd : T.Nodup)
    (cover : ∀ t ∈ T, (∃ h ∈ L, t ∈ claimed h) ∨
      (∃ h ∈ L, ∃ k ∈ L, P h ≠ P k ∧ t = h ^^^ k))
    (cap : ∀ h ∈ L, (claimed h).length ≤ if P h then 2 else 1) :
    T.length ≤ 7 := by
  obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L = [a,b,c] := by
    cases L with
    | nil => simp at len
    | cons a L =>
      cases L with
      | nil => simp at len
      | cons b L =>
        cases L with
        | nil => simp at len
        | cons c L =>
          have e : L.length = 0 := by simp only [List.length_cons] at len;omega
          exact ⟨a,b,c,by rw [List.eq_nil_of_length_eq_zero e]⟩
  let pair := fun x y => if P x = P y then [] else [x ^^^ y]
  let R := claimed a ++ claimed b ++ claimed c ++ pair a b ++ pair a c ++ pair b c
  have bound : T.length ≤ R.length := by
    apply MC.Reverse.subLen nd
    intro t m
    rcases cover t m with ⟨h,u,v⟩|⟨h,u,k,w,p,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at u
      rcases u with rfl|rfl|rfl <;> simp [R,v]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u w
    rcases u with rfl|rfl|rfl <;> rcases w with rfl|rfl|rfl
    all_goals first | exact (p rfl).elim | simp [R,pair,p,Ne.symm p,BitVec.xor_comm]
  have ha := cap a (by simp)
  have hb := cap b (by simp)
  have hc := cap c (by simp)
  apply Nat.le_trans bound
  cases x : P a <;> cases y : P b <;> cases z : P c <;>
    simp [R,pair,x,y,z] at ha hb hc ⊢ <;> omega

#print axioms paritySeven
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
