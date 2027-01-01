import TraceMoves
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000

/-- Canonical merging creates no odd intermediate besides the final root. -/
theorem combo (v : Mask) (Q : Board) (us : Word) (hp : 0 < us.length) :
    ∃ r ds, ds.length + 1 = us.length ∧ bit r = k us % 2 ∧
      Exchange (bundle v us ++ Q) ((v,r)::Q) [] ds 0 (gain v us.length (k us)) ∧
      X ds = (k us : Int)/2 ∧ Y ds = fcount us.length (k us) ∧
      (∃ V, Flow (bundle v us ++ Q) ((v,r)::Q) [] ds [] V) ∧
      ∀ y ∈ ds.map val, oddMask y = true → y = r := by
  by_cases m : 2 ≤ us.length
  · obtain ⟨a,b,xs,e,g⟩ := samePair m
    have l := e.length_eq
    have j : k us = k (a::b::xs) := perm_sum (e.map bit)
    obtain ⟨r,ds,n,h,t,xx,yy,⟨V,flow⟩,root⟩ := combo v Q ((a ^^^ b)::xs) (by simp)
    have u := (merge v a b (bundle v xs ++ Q)).next t
    have perm : (bundle v us ++ Q).Perm ((v,a)::(v,b)::(bundle v xs ++ Q)) :=
      (e.map _).append_right Q
    refine ⟨r,ds++[(a,b)],?_,?_,?_,?_,?_,?_,?_⟩
    · rw [List.length_append,l];simp at n ⊢;omega
    · rw [j,k_mod];exact h
    · rw [l,j,gain_rec _ _ _ _ g]
      simpa only [Int.add_comm (wt _ _),Int.zero_add,List.append_nil] using u.before perm
    · rw [X_append,xx,j]
      change _ + (oo (a,b) + 0) = _
      simp only [oo,k_cons,bit,odd_additive _ _]
      cases oddMask a <;> cases oddMask b <;> simp <;> omega
    · rw [Y_append,yy,l,j]
      change _ + (ee (a,b) + 0) = _
      have kn := k_le xs
      simp only [ee,fcount,List.length_cons,k_cons,bit,odd_additive _ _]
      rcases g with rfl|e
      · cases oddMask a <;> cases oddMask b <;> decide
      · rw [e]; cases oddMask b <;> simp <;> omega
    · exact ⟨V++[v],((traceMerge v a b (bundle v xs ++ Q)).before perm).next flow⟩
    · intro y m oy
      rw [List.map_append] at m
      rcases List.mem_append.mp m with old|new
      · exact root _ old oy
      have eq : y = a ^^^ b := by simpa [val] using new
      subst y
      rcases g with rfl|e
      · have sz : ds = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons,List.length_nil] at n;omega)
        subst ds
        have tr := flow.countR (a ^^^ b)
        have z : (a ^^^ b) = r := by
          apply Classical.byContradiction; intro ne
          simp [bundle,side,uses,Ne.symm ne] at tr
        exact z
      rw [odd_additive _ _,e,Bool.xor_self] at oy
      contradiction
  · match us with
    | [] => simp at hp
    | a::xs =>
      have z : xs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at m;omega)
      subst xs
      refine ⟨a,[],rfl,?_,?_,?_,?_,⟨[],Flow.perm (.refl _)⟩,by simp⟩
      · rw [k_cons]; change bit a = (bit a + 0) % 2
        unfold bit; cases oddMask a <;> decide
      · change Exchange ((v,a)::Q) ((v,a)::Q) [] [] 0 (gain v 1 (bit a))
        rw [gain_single];exact triv _
      · rw [k_cons];unfold bit;cases oddMask a <;> decide
      · rw [k_cons,List.length_cons];unfold bit;cases oddMask a <;> decide
termination_by us.length
decreasing_by simp [l]

end MC.Reverse
