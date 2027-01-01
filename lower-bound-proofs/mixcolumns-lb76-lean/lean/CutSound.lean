import CutScan
namespace MC.Cut
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
variable {A B : Tile} {x y : Nib} {xs : List Nib}
theorem baseBound (A : Tile) : base (mat A) ≤ A.length := by
  have one : ∀ x y : Nib, base (mat [(x,y)]) ≤ 1 := by native_decide
  match A with
  | [] => decide
  | [(a,b)] => exact one a b
  | _::_::L => unfold base;split <;> try split
               all_goals simp only [List.length_cons];omega

theorem reord (p : A.Perm B) : mat A = mat B := by
  induction p with
  | nil => rfl
  | cons a _ ih => change add a.1 a.2 (mat _) = add _ _ (mat _);rw [ih]
  | swap a b L =>
    change add b.1 b.2 (add a.1 a.2 (mat L)) = add a.1 a.2 (add b.1 b.2 (mat L))
    have aux (a b c : Nib) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by bv_decide
    simp only [add,aux]
  | trans _ _ i j => exact i.trans j

theorem choice (v : A.map Prod.fst ⊆ xs) : y ∈ next x xs (add x y (mat A)) := by
  unfold next;split
  next h =>
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
    have casesX : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 :=
      (show ∀ z : Nib, atom z → z = 1 ∨ z = 2 ∨ z = 4 ∨ z = 8 by native_decide) _ a
    have q : entry x (mat A) = 0 := by
      induction A with
      | nil => simp [mat,entry]
      | cons p A ih =>
        obtain ⟨m,n⟩ := List.cons_subset.mp v
        have d := beq_iff_eq.mp (List.all_eq_true.mp c _ m)
        have e := ih n
        change entry x (add p.1 p.2 (mat A)) = _
        generalize mat A = t at *
        rcases casesX with rfl|rfl|rfl|rfl <;> simp [entry,add] at e ⊢ <;> bv_decide
    simp only [List.mem_singleton]
    generalize mat A = t at *
    rcases casesX with rfl|rfl|rfl|rfl <;> simp [entry,add] at q ⊢ <;> bv_decide
  exact (show ∀ z, z ∈ nibs by native_decide) y

def cover (L R : Dict) (A : Tile) := ∀ p ∈ A, inside p.1 L ∧ inside p.2 R
def Up (f : Price) := ∀ l r L R : Dict, l ||| L = L → r ||| R = R → f l r ≤ f L R
theorem feeUp (b : Bool) : Up (fee b) :=
  fun _ _ _ _ a c => Nat.add_le_add (mono _ _ _ _ a) (mono _ _ _ _ c)

theorem scanBound (f : Price) (up : Up f) (goal : Nat) (L R : Dict)
    (xs : List Nib) (A : Tile) (l r : Dict) (k : Nat)
    (sub : A.map Prod.fst ⊆ xs) (nd : (A.map Prod.fst).Nodup)
    (cv : cover L R A) (sl : l ||| L = L) (sr : r ||| R = R)
    (chk : scan f goal xs (mat A) l r k = true) :
    goal ≤ k + A.length + f L R := by
  have z := up l r L R sl sr
  induction xs generalizing A l r k with
  | nil =>
    have u := of_decide_eq_true (show decide (goal ≤ k + f l r) = true from chk)
    omega
  | cons x xs ih =>
    rw [scan] at chk
    split at chk
    · have := baseBound A;omega
    have pick : ∃ y B, (mat A = add x y (mat B)) ∧
        B.map Prod.fst ⊆ xs ∧ (B.map Prod.fst).Nodup ∧ cover L R B ∧
        (y = 0 ∧ B.length = A.length ∨
         (inside x L ∧ inside y R) ∧ B.length + 1 = A.length) := by
      by_cases p : x ∈ A.map Prod.fst
      · obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp p
        change a = x at e
        subst a
        have v := List.perm_cons_erase m
        have w := v.map Prod.fst
        obtain ⟨j,d⟩ := List.nodup_cons.mp (w.nodup_iff.mp nd)
        refine ⟨b,_,reord v,?_,d,fun _ o => cv _ (v.mem_iff.mpr (List.mem_cons_of_mem _ o)),
          .inr ⟨cv _ m,v.length_eq.symm⟩⟩
        intro u i
        exact (List.mem_cons.mp (sub (w.mem_iff.mpr (List.mem_cons_of_mem _ i)))).resolve_left
          (fun eq => j (eq ▸ i))
      refine ⟨0,A,by simp [add],?_,nd,cv,.inl ⟨rfl,rfl⟩⟩
      intro u i;exact (List.mem_cons.mp (sub i)).resolve_left (fun eq => p (eq ▸ i))
    obtain ⟨y,B,m,v,d,c,h⟩ := pick
    rw [m] at chk
    have test := List.all_eq_true.mp chk y (choice v)
    split at test
    next eq =>
      rw [beq_iff_eq.mp eq,show add x 0 (mat B) = mat B by simp [add]] at test
      have g := ih B l r k v d c sl sr test z
      omega
    next u =>
      have o : y ≠ 0 := fun t => u (beq_iff_eq.mpr t)
      obtain ⟨⟨a,b⟩,j⟩ := h.resolve_left (fun e => o e.1)
      have s : (flag x ||| l) ||| L = L := by rw [BitVec.or_assoc,sl];exact a
      have t : (flag y ||| r) ||| R = R := by rw [BitVec.or_assoc,sr];exact b
      rw [show add x y (add x y (mat B)) = mat B by simp [add,←BitVec.xor_assoc]] at test
      have g := ih B _ _ (k+1) v d c s t test (up _ _ _ _ s t)
      omega

theorem sound {f : Price} {n : Nat} {m : Mat} {L R : Dict}
    (c : certified f n m = true) (u : Up f) (q : mat A = m)
    (nz : ∀ p ∈ A, p.1 ≠ 0) (nd : (A.map Prod.fst).Nodup) (v : cover L R A) :
    n ≤ A.length + f L R := by
  have sub : A.map Prod.fst ⊆ order := by
    intro x h
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp h
    exact (show ∀ a : Nib, a ≠ 0 → a ∈ order by native_decide) _ (nz _ i)
  rw [← q] at c
  simpa using scanBound f u n L R order A 0 0 0 sub nd v (by simp) (by simp) c
#print axioms MC.Cut.sound
end MC.Cut
