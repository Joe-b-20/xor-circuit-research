import PlaneRows
namespace MC.Plane
open MC.Paint
set_option maxHeartbeats 3000000

theorem card_cons (x : Nat) (L : List Nat) :
    card (x::L) = card L + (if x ∈ L then 0 else 1) := by
  by_cases h : x ∈ L <;> simp [card,palette,h]

theorem fresh_card (X S : List Nat) : card (X.reverse ++ S) = card S + fresh X S := by
  induction X generalizing S with
  | nil => simp [fresh]
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,ih,card_cons,fresh,Nat.add_assoc]

theorem fresh_mono (X : List Nat) {A B : List Nat} (sub : A ⊆ B) :
    fresh X B ≤ fresh X A := by
  induction X generalizing A B with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [fresh,fresh]
    apply Nat.add_le_add
    · by_cases h : x ∈ A
      · simp [h,sub h]
      · simp [h];split <;> omega
    · exact ih (List.cons_subset_cons _ sub)

def seen (c : Mask → Nat) : Nat → List Nat
  | 0 => (layer c 7).list
  | j+1 => (layer c j).list.reverse ++ seen c j

theorem used (c : Mask → Nat) (j : Nat) (hj : j ≤ 7) :
    (layer c 7).list ++ (layer c (prev j)).list ⊆ seen c j := by
  have top (n : Nat) : (layer c 7).list ⊆ seen c n := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [seen]
      exact fun _ h => List.mem_append.mpr (.inr (ih h))
  intro v m
  rcases List.mem_append.mp m with m|m
  · exact top j m
  cases j with
  | zero => exact m
  | succ k =>
    have e : prev (k+1) = k := by unfold prev; omega
    rw [e] at m
    rw [seen]
    exact List.mem_append.mpr (.inl (List.mem_reverse.mpr m))

theorem running {gs : List Gate} {c : Mask → Nat} (hc : Computes gs)
    (paint : Paints gs c) (j : Nat) (hj : j ≤ 7) :
    card (seen c j) ≤ bound (layer c 7) (layer c (prev j)) j := by
  induction j with
  | zero =>
    have i := (certify (legal hc paint 0 (by decide))).1 rfl
    have e := fresh_card (layer c 7).list []
    rw [List.append_nil,show card [] = 0 by rfl,Nat.zero_add] at e
    have l := mono (show (layer c 7).list ⊆ (layer c 7).list.reverse from
      fun _ m => List.mem_reverse.mpr m)
    exact Nat.le_trans l (e.symm ▸ i : card (layer c 7).list.reverse ≤ _)
  | succ j ih =>
    have pre := ih (by omega)
    have pos : 0 < card (seen c j) := by
      have m := used c j (by omega)
      have n : (layer c 7).a ∈ seen c j := m (by simp [Four.list])
      have d := List.length_pos_of_mem (mem.mpr n)
      exact d
    have plus := (certify (legal hc paint j (by omega))).2.2 j (by omega) rfl
      (Nat.lt_of_lt_of_le pos pre)
    have e : prev (j+1) = j := by unfold prev; omega
    rw [seen,fresh_card,e]
    exact Nat.le_trans (Nat.add_le_add pre (fresh_mono _ (used c j (by omega)))) plus

def order : List Mask :=
  [6,5,4,3,2,1,0].flatMap (fun j => [bitAt 3 j,bitAt 2 j,bitAt 1 j,bitAt 0 j]) ++
    [bitAt 0 7,bitAt 1 7,bitAt 2 7,bitAt 3 7]

theorem cover (c : Mask → Nat) : inputs.map c ⊆ seen c 7 := by
  have test : inputs.all order.contains = true := by native_decide
  have h : ∀ x ∈ inputs, x ∈ order := fun x m => List.contains_iff_mem.mp (List.all_eq_true.mp test x m)
  intro v m
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (l := order) (f := c) (h x hx)

theorem eight {gs : List Gate} {c : Mask → Nat} (hc : Computes gs)
    (paint : Paints gs c) : card (inputs.map c) ≤ 8 := by
  have last := (certify (legal hc paint 7 (by decide))).2.1 rfl rfl
  exact Nat.le_trans (mono (cover c)) (Nat.le_trans (running hc paint 7 (by decide)) last)

theorem twenty_four {gs : List Gate} (hc : Computes gs) : 24 ≤ joins gs := by
  obtain ⟨c,p,n⟩ := coloring hc.1
  have := eight hc p
  omega

#print axioms MC.Plane.twenty_four
end MC.Plane
