import RankBoard
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums included)
open Joint Kind
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
variable {j i t : Nat} {I J K : Word} {A B : Board} {G D Q : List Gate}
variable {ρ : Mask → Mask} {x : Mask}

/-- For group 3, keep the two undamaged local matrices at full price.
The third matrix has rank three before editing. For group 7, the diagonal
matrix has rank four before editing. Its nominal charge is nine. -/
theorem lastTwo (h : j = 3 ∨ j = 7)
    (pure : ∀ x ∈ I, Pure x) (wf : containsAll I Q)
    (out : ∀ x ∈ primary (col j), ρ x ∈ Q.map val ++ I)
    (loc : ∀ x ∈ primary (col j), localTo 7 (x ^^^ ρ x))
    (errs : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& stripe 7 ∈ sums K) :
    billAt j ≤ feeAt I j + Q.length + 4 + K.length + (if j = 7 then 5 else 0) := by
  have s : j ∈ positions := by rcases h with rfl|rfl <;> decide
  obtain ⟨B,D,f,d,n⟩ := changedFactor wf out
  have p := fun x u => pure x (f.src u)
  let r := book j (D.map val ++ side (col j))
  have cv (i : Nat) : cover (book i I) r (tile i j B) := by
    intro t u
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp m).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) (u : i ∈ positions) (v : stripe 7 &&& stripe i = 0) :
      mat (tile i j B) = MC.Cut.view i j (col j) := by
    apply viewStable u f
    intro x m
    have w := loc _ m
    unfold localTo at w;bv_decide
  obtain ⟨a,b,_,z,_,t⟩ := facts j s
  have pos := t (prev j) (List.mem_cons_of_mem _ List.mem_cons_self)
  have off : stripe 7 &&& stripe (prev j) = 0 := by rcases h with rfl|rfl <;> decide
  have v := sound (verified step) (growing step) ((eq _ pos off).trans b) (MC.Cut.nonzero _ _ _)
    (distinct pos d p) (cv _)
  have q : R step r + R diag r ≤ D.length := by
    have l := charges f.run j
    rw [z,Nat.add_zero] at l
    exact Nat.le_trans (budgets r).2.2.2.2.1 l
  have no : ¬dropHigh j := by rcases h with rfl|rfl <;> decide
  have l : ¬freePos (prev j) := by rcases h with rfl|rfl <;> decide
  have y := sparse s p
  simp only [price,due] at v
  rw [billAt,if_neg no,feeAt,if_neg no,if_neg l,needed]
  unfold uses lanes at y
  rcases h with rfl|rfl
  · have u := sound (verified diag) (growing diag)
      ((eq 3 s (by decide)).trans a) (MC.Cut.nonzero _ _ _) (MC.Cut.distinct s d p) (cv 3)
    have rr := rankBill s (by decide : 7 ∈ positions) f
      (K:=(primary (col 3)).take 3) (by decide) (by unfold IndependentAt; native_decide) errs
    rw [show ((primary (col 3)).take 3).length = 3 by rfl] at rr
    simp only [price,due] at u
    simp only [show extra 3 = true by decide,if_true,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,if_neg (by decide : ¬ 3 = 7)] at y ⊢
    omega
  · have rr := rankBill s s f (K:=primary (col 7)) (List.Subset.refl _)
      (by unfold IndependentAt; native_decide) errs
    rw [show (primary (col 7)).length = 4 by rfl] at rr
    simp only [show extra 7 = false by decide,Bool.false_eq_true,if_false,if_true,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢
    omega

end MC.Cut.Strip.RankEdit
