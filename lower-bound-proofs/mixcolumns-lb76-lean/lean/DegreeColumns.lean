import SeparationResult

namespace MC.Bipolar
open MC.Cut MC.Reverse
set_option maxHeartbeats 2500000
variable {U : List (Nib × Nib)}

def column (U : List (Nib × Nib)) (j : Nib) := U.filter fun p => decide (p.2 = j)
private def rest (U : List (Nib × Nib)) (j : Nib) := U.filter fun p => !decide (p.2 = j)

@[simp] theorem memColumn {j : Nib} {p : Nib × Nib} :
    p ∈ column U j ↔ p ∈ U ∧ p.2 = j := by simp [column]

private theorem memRest {j : Nib} {p : Nib × Nib} :
    p ∈ rest U j ↔ p ∈ U ∧ p.2 ≠ j := by simp [rest]

private theorem restSize (U : List (Nib × Nib)) (j : Nib) :
    (column U j).length + (rest U j).length = U.length ∧
    (distinctKeys Prod.snd U).length ≤ 1 + (distinctKeys Prod.snd (rest U j)).length := by
  constructor
  · have h := (List.filter_append_perm (fun p => decide (p.2 = j)) U).length_eq
    rw [List.length_append] at h
    exact h
  have inc : distinctKeys Prod.snd U ⊆ j :: distinctKeys Prod.snd (rest U j) := by
    intro y h
    obtain ⟨p,m,rfl⟩ := (spec _ _ _).mp h
    by_cases a : p.2 = j
    · exact List.mem_cons.mpr (.inl a)
    exact List.mem_cons.mpr (.inr (mem _ (memRest.mpr ⟨m,a⟩)))
  have t := subLen (nodup Prod.snd U) (fun _ m => inc m)
  rw [List.length_cons] at t
  omega

theorem columnRoom (U : List (Nib × Nib)) (j : Nib) :
    (column U j).length + (distinctKeys Prod.snd U).length ≤ U.length + 1 := by
  obtain ⟨r,t⟩ := restSize U j
  have := length Prod.snd (rest U j)
  omega

theorem columnLabels (nd : U.Nodup) (j : Nib) :
    ∃ L : List Nib, L.Nodup ∧ L ⊆ distinctKeys Prod.fst U ∧
      L.length = (column U j).length ∧ (∀ i, i ∈ L ↔ (i,j) ∈ U) := by
  refine ⟨(column U j).map Prod.fst,?_,?_,List.length_map _,?_⟩
  · apply List.pairwise_map.mpr
    have d : (column U j).Nodup := nd.sublist List.filter_sublist
    apply List.Pairwise.imp_of_mem _ d
    intro a b ma mb ne eq
    exact ne (Prod.ext eq ((memColumn.mp ma).2.trans (memColumn.mp mb).2.symm))
  · intro x h
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact mem _ (memColumn.mp m).1
  intro i
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,m,e⟩ := List.mem_map.mp h
    obtain ⟨k,l⟩ := memColumn.mp m
    change a = i at e
    change b = j at l
    rwa [←e,←l]
  intro m
  exact List.mem_map.mpr ⟨(i,j),memColumn.mpr ⟨m,rfl⟩,rfl⟩

/-- If one column contains four cells, all three possible duplications
    occur there. No other column contains more than one cell. -/
theorem columnFour (nd : U.Nodup) (n : U.length ≤ 8)
    (s : 5 ≤ (distinctKeys Prod.snd U).length) {j : Nib} (d : 4 ≤ (column U j).length) :
    U.length = 8 ∧ (distinctKeys Prod.snd U).length = 5 ∧ (column U j).length = 4 ∧
      (∀ k, k ≠ j → (column U k).length ≤ 1) ∧
      ∃ L : List Nib, L.Nodup ∧ L ⊆ distinctKeys Prod.fst U ∧ L.length = 4 ∧
        (∀ i, i ∈ L ↔ (i,j) ∈ U) := by
  obtain ⟨r,t⟩ := restSize U j
  have := length Prod.snd (rest U j)
  obtain ⟨L,a,b,c,e⟩ := columnLabels nd j
  refine ⟨by omega,by omega,by omega,?_,L,a,b,by omega,e⟩
  intro k ne
  have h : column (rest U j) k = column U k := by
    unfold column rest
    rw [List.filter_filter]
    congr 1
    funext p
    by_cases eq : p.2 = k
    · simp [eq,ne]
    simp [eq]
  have q := columnRoom (rest U j) k
  rw [h] at q
  omega

/-- A three-cell column leaves at most one other pair. At six or more
    distinct columns, no further pair is possible. -/
theorem columnThree (n : U.length ≤ 8) (s : 5 ≤ (distinctKeys Prod.snd U).length)
    {j : Nib} (d : (column U j).length = 3) :
    ∃ V : List (Nib × Nib), V ⊆ U ∧ (∀ p, p ∈ V ↔ p ∈ U ∧ p.2 ≠ j) ∧
      (allPairs Prod.snd V).length ≤ 6 - (distinctKeys Prod.snd U).length := by
  let V := rest U j
  refine ⟨V,List.filter_sublist.subset,fun _ => memRest,?_⟩
  obtain ⟨r,t⟩ := restSize U j
  have h := allBound Prod.snd V
  have b : V.length - (distinctKeys Prod.snd V).length ≤ 1 := by unfold V;omega
  have a : V.length - (distinctKeys Prod.snd V).length ≤ 6 - (distinctKeys Prod.snd U).length :=
    by unfold V;omega
  have k : V.length - (distinctKeys Prod.snd V).length + 1 ≤ 2 := by omega
  have := Nat.mul_le_mul k a
  omega

private def cells (U : List (Nib × Nib)) : List Nib → Nat
| [] => 0
| j::J => (column U j).length + cells U J

private theorem addCell (p : Nib × Nib) (U : List (Nib × Nib)) (J : List Nib) (n : J.Nodup) :
    cells (p::U) J = cells U J + if p.2 ∈ J then 1 else 0 := by
  induction J with
  | nil => simp [cells]
  | cons j J ih =>
    obtain ⟨m,h⟩ := List.nodup_cons.mp n
    rw [cells,cells,ih h]
    by_cases q : p.2 = j
    · simp [column,q,m,Nat.add_comm,Nat.add_left_comm]
    simp [column,q,Nat.add_assoc]

private theorem cellsCount (U : List (Nib × Nib)) (J : List Nib) (n : J.Nodup)
    (c : ∀ p ∈ U, p.2 ∈ J) : cells U J = U.length := by
  induction U with
  | nil =>
    clear c n
    induction J with
    | nil => rfl
    | cons j J ih => simp [cells,column,ih]
  | cons p U ih =>
    rw [List.length_cons,addCell p U J n,if_pos (c _ List.mem_cons_self)]
    rw [ih (fun x m => c _ (List.mem_cons_of_mem _ m))]

private theorem smallPairCount (h : ∀ j, (column U j).length ≤ 2)
    (f : List (Nib × Nib) → List ((Nib × Nib) × (Nib × Nib)))
    (J : List Nib) (s : J ⊆ distinctKeys Prod.snd U)
    (single : ∀ x, (f [x]).length = 0) (double : ∀ x y, (f [x,y]).length = 1) :
    (J.flatMap fun j => f (column U j)).length + J.length = cells U J := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp s
    obtain ⟨p,l,e⟩ := (spec _ _ _).mp m
    have pos : 0 < (column U j).length := List.length_pos_of_mem (memColumn.mpr ⟨l,e⟩)
    have le := h j
    have u : (f (column U j)).length + 1 = (column U j).length := by
      cases k : column U j with
      | nil => rw [k] at pos;contradiction
      | cons x T =>
        cases T with
        | nil => rw [single];rfl
        | cons y L =>
          rw [k,List.length_cons,List.length_cons] at le
          rw [List.eq_nil_of_length_eq_zero (by omega : L.length = 0),double];rfl
    rw [List.flatMap_cons,List.length_append,List.length_cons,cells]
    have := ih t
    omega

/-- With no column larger than two, each repeated column label
    accounts for exactly one pair. No distinctness assumption is needed. -/
theorem columnSmall (h : ∀ j, (column U j).length ≤ 2) :
    (allPairs Prod.snd U).length ≤ U.length - (distinctKeys Prod.snd U).length := by
  suffices e : (allPairs Prod.snd U).length + (distinctKeys Prod.snd U).length =
      cells U (distinctKeys Prod.snd U) by
    rw [cellsCount U _ (nodup Prod.snd U) (fun _ m => mem _ m)] at e
    omega
  unfold allPairs
  apply smallPairCount h _ _ (List.Subset.refl _)
  · intro x;rfl
  intro x y;rfl

end MC.Bipolar
