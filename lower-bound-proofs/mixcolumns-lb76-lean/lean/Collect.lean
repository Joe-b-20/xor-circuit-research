import Moves
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 2000000

theorem Exchange.before {A B C : Board} {gs ds : List Gate} {s t : Int}
    (e : Exchange B C gs ds s t) (p : A.Perm B) : Exchange A C gs ds s t := by
  simpa only [List.nil_append,List.append_nil,Int.zero_add] using (permute p).next e

theorem Exchange.after {A B C : Board} {gs ds : List Gate} {s t : Int}
    (e : Exchange A B gs ds s t) (p : B.Perm C) : Exchange A C gs ds s t := by
  simpa only [List.nil_append,List.append_nil,Int.add_zero] using e.next (permute p)

theorem samePair {us : Word} (h : 2 ≤ us.length) :
    ∃ a b xs, us.Perm (a::b::xs) ∧ (xs = [] ∨ oddMask a = oddMask b) := by
  match us with
  | [] | [_] => simp at h
  | [a,b] => exact ⟨a,b,[],.refl _,.inl rfl⟩
  | a::b::c::xs =>
    by_cases m : oddMask a = oddMask b
    · exact ⟨a,b,_,.refl _,.inr m⟩
    by_cases n : oddMask a = oddMask c
    · exact ⟨a,c,_,.cons a (.swap _ _ _),.inr n⟩
    have p : oddMask b = oddMask c := by
      cases ea : oddMask a <;> cases eb : oddMask b <;> cases ec : oddMask c <;> simp_all
    exact ⟨b,c,a::xs,(List.Perm.swap b a _).trans (.cons b (.swap c a _)),.inr p⟩

theorem k_cons (x : Mask) (xs : Word) : k (x::xs) = bit x + k xs := rfl
theorem k_le (xs : Word) : k xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [k_cons,List.length_cons]
    have s : bit x ≤ 1 := by unfold bit;cases oddMask x <;> decide
    omega
theorem k_mod (a b : Mask) (xs : Word) :
    k (a::b::xs) % 2 = k ((a ^^^ b)::xs) % 2 := by
  rw [k_cons,k_cons,k_cons]
  unfold bit
  rw [odd_additive _ _]
  cases oddMask a <;> cases oddMask b <;> simp <;> omega

theorem perm_sum {xs ys : List Nat} (p : xs.Perm ys) : xs.sum = ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ i j => exact i.trans j

def oo (g : Gate) : Int := if oddMask g.1 && oddMask g.2 then 1 else 0
def ee (g : Gate) : Int := if !oddMask g.1 && !oddMask g.2 then 1 else 0
def X (gs : List Gate) := (gs.map oo).sum
def Y (gs : List Gate) := (gs.map ee).sum
def fcount (d n : Nat) : Int := max 0 ((d : Int) - ((n : Int)+1)/2 - 1)
theorem X_append (as bs : List Gate) : X (as++bs) = X as + X bs := by induction as <;> simp_all [X, Int.add_assoc]
theorem Y_append (as bs : List Gate) : Y (as++bs) = Y as + Y bs := by induction as <;> simp_all [Y, Int.add_assoc]
theorem X_range (gs : List Gate) : 0 ≤ X gs ∧ X gs ≤ (gs.length : Int) := by
  induction gs with
  | nil => simp [X]
  | cons g gs ih =>
    rw [show X (g::gs) = oo g + X gs by simp [X],List.length_cons]
    unfold oo; split <;> omega

theorem combine (v : Mask) (Q : Board) (us : Word) (hp : 0 < us.length) :
    ∃ r ds, ds.length + 1 = us.length ∧ bit r = k us % 2 ∧
      Exchange (bundle v us ++ Q) ((v,r)::Q) [] ds 0 (gain v us.length (k us)) ∧
      X ds = (k us : Int)/2 ∧ Y ds = fcount us.length (k us) := by
  by_cases m : 2 ≤ us.length
  · obtain ⟨a,b,xs,e,g⟩ := samePair m
    have l := e.length_eq
    have j : k us = k (a::b::xs) := perm_sum (e.map bit)
    obtain ⟨r,ds,n,h,t,xx,yy⟩ := combine v Q ((a ^^^ b)::xs) (by simp)
    have u := (merge v a b (bundle v xs ++ Q)).next t
    have perm : (bundle v us ++ Q).Perm ((v,a)::(v,b)::(bundle v xs ++ Q)) :=
      (e.map _).append_right Q
    refine ⟨r,ds++[(a,b)],?_,?_,?_,?_,?_⟩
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
  · match us with
    | [] => simp at hp
    | a::xs =>
      have z : xs = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at m;omega)
      subst xs
      refine ⟨a,[],rfl,?_,?_,?_⟩
      · rw [k_cons]; change bit a = (bit a + 0) % 2
        unfold bit; cases oddMask a <;> decide
      · change Exchange ((v,a)::Q) ((v,a)::Q) [] [] 0 (gain v 1 (bit a))
        rw [gain_single];exact triv _
      · rw [k_cons,List.length_cons];unfold bit;cases oddMask a <;> decide
termination_by us.length
decreasing_by simp [l]

theorem divide (v : Mask) (A : Board) : ∃ xs Q, A.Perm (bundle v xs ++ Q) ∧
    ∀ p ∈ Q, p.1 ≠ v := by
  induction A with
  | nil => exact ⟨[],[],.refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨xs,Q,e,d⟩ := ih
    rcases p with ⟨a,b⟩
    by_cases m : a = v
    · subst a; exact ⟨b::xs,Q,e.cons _,d⟩
    exact ⟨xs,(a,b)::Q,(e.cons _).trans (List.perm_cons_append_cons _ (.refl _)),by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact m
      exact d _ h⟩

end MC.Reverse
