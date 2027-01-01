import StripColumn
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Kind
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
variable {I J : Word} {Q : List Gate} {j : Nat}

def dropHigh (j : Nat) := j == 1 || j == 4
def billAt (j : Nat) := if dropHigh j then 14 else needed j
def feeAt (I : Word) (j : Nat) :=
  L (if dropHigh j then first else diag) (book j I) +
  L (if freePos (prev j) then start else step) (book (prev j) I)

theorem feesAt (I : Word) : (positions.map (feeAt I)).sum ≤ total I := by
  let a i := L (if dropHigh i then first else diag) (book i I)
  let b i := L (if freePos i then start else step) (book i I)
  have e : (positions.map (feeAt I)).sum = (positions.map fun i => a i + b i).sum := rotate a b
  rw [e,total]
  generalize positions = s
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    obtain ⟨_,_,u,_,_,_,v,w,_⟩ := budgets (book i I)
    unfold a b bill
    split <;> split <;> omega

theorem intact (h : j ∈ positions) (m : ¬dropHigh j)
    (pure : ∀ x ∈ I, Pure x) (wf : containsAll I Q)
    (out : primary (col j) ⊆ Q.map val ++ I) :
    billAt j ≤ feeAt I j + Q.length + 4 := by
  obtain ⟨B,D,f,d,n⟩ := factor wf out
  rw [show (col j).length = 4 from rfl] at n
  have p := fun x u => pure x (f.src u)
  let r := book j (D.map val ++ side (col j))
  have cv (i : Nat) : cover (book i I) r (tile i j B) := by
    intro t u
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i j B) = view i j (col j) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  obtain ⟨a,b,c,z,_,s⟩ := facts j h
  have u := sound (verified diag) (growing diag) ((eq j).trans a) (nonzero _ _ _)
    (distinct h d p) (cv j)
  have v := sound (verified step) (growing step) ((eq (prev j)).trans b) (nonzero _ _ _)
    (distinct (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) d p) (cv (prev j))
  have q : R step r + R diag r ≤ D.length := by
    have l := charges f.run j
    rw [z,Nat.add_zero] at l
    exact Nat.le_trans (budgets r).2.2.2.2.1 l
  have l : ¬freePos (prev j) :=
    (show ∀ i ∈ positions, ¬dropHigh i → ¬freePos (prev i) by native_decide) _ h m
  have y := sparse h p
  simp only [price,due] at u v
  rw [billAt,if_neg m,feeAt,if_neg m,if_neg l,needed]
  unfold uses lanes at y
  by_cases e : extra j
  · have w := sound testHub (fun _ _ _ _ _ _ => Nat.le_refl _) ((eq 7).trans (c e))
      (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
    simp only [e,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢
    omega
  simp only [if_neg e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢
  omega

theorem segment (h : j ∈ positions) (pure : ∀ x ∈ I, Pure x)
    (u : if dropHigh j then Permits I J j else J = I)
    (wf : containsAll J Q) (out : primary (col j) ⊆ Q.map val ++ J) :
    billAt j ≤ feeAt I j + Q.length + 4 := by
  split at u
  next e =>
    have a := column h pure u wf out
    obtain ⟨b,c,d,k,l⟩ := (show ∀ i ∈ positions, dropHigh i →
      req i = 14 ∧ ak i = first ∧ bk i = Kind.start ∧ freePos i = false ∧ freePos (prev i) by
        native_decide) _ h e
    rw [b,quota,c,d,src,k,if_neg (by decide), (budgets (src I (prev j))).2.2.1] at a
    rw [billAt,if_pos e,feeAt,if_pos e,if_pos l,(budgets (book (prev j) I)).2.2.1]
    exact a
  next e => subst J;exact intact h e pure wf out

theorem sum83 (I : Word) (q d : Nat → Nat)
    (h : ∀ j ∈ positions, billAt j + d j ≤ feeAt I j + q j + 4) :
    83 + (positions.map d).sum ≤ (positions.map (feeAt I)).sum + (positions.map q).sum := by
  have b (s : List Nat) (v : s ⊆ positions) :
      (s.map billAt).sum + (s.map d).sum ≤ (s.map (feeAt I)).sum + (s.map q).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have f := h _ a
      have g := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  have w := b positions (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at w
  omega
#print axioms MC.Cut.Strip.sum83
end MC.Cut.Strip
