import Regional
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 4000000
noncomputable section
variable {F : List Gate} {r : Nat}

theorem priceSum (F : List Gate) : (blocks.map (guaranteed F)).sum =
    2*(affected F).length + (branchBlocks F).length := by
    unfold branchBlocks affected
    generalize blocks = L
    induction L with
    | nil => rfl
    | cons i L ih =>
      rw [List.map_cons,List.sum_cons,ih,guaranteed,List.filter_cons]
      by_cases c : crosses F i
      · rw [if_pos c,if_pos (decide_eq_true c),List.length_cons,List.filter_cons]
        by_cases v : ¬Single F (atBlock i) ∨ Forked F i
        · rw [if_pos v,if_pos (decide_eq_true v),List.length_cons];omega
        rw [if_neg v,if_neg (fun w => v (of_decide_eq_true w))];omega
      rw [if_neg c,if_neg (fun a => c (of_decide_eq_true a))];omega
def Saturated (F : List Gate) :=
    (∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧ Bundle.totalCost P = 88 ∧
      ∀ r ∈ blocks, amountIn r (Routes.size F) =
        guaranteed F r + amountIn r (Bundle.size P)) ∧
    (∀ r ∈ blocks, ExactSaving F r (guaranteed F r)) ∧
    (∀ r ∈ affected F, Drop.Light F r)

theorem equalityCase (p : Valid F)
    (c : routedCost F = 88 + 2*(affected F).length + (branchBlocks F).length) : Saturated F := by
  obtain ⟨d,Q,e,h,v,a,_,w⟩ := regionMinimum p
  have b := Bundle.cost88 v
  have low (r) : guaranteed F r ≤ d r := (e r).2 _ (floorIn p r)
  have bounds (L : List Nat) : (L.map (guaranteed F)).sum ≤ (L.map d).sum := by
    induction L with
    | nil => simp
    | cons i L ih => exact Nat.add_le_add (low i) ih
  have u := bounds blocks
  have s := priceSum F
  have force (L : List Nat) (k : (L.map (guaranteed F)).sum = (L.map d).sum) :
      ∀ i ∈ L, guaranteed F i = d i := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have := bounds L
      have := low i
      simp only [List.map_cons,List.sum_cons] at k
      intro j m
      rcases List.mem_cons.mp m with rfl|q
      · omega
      exact ih (by omega) j q
  have z := force blocks (by omega)
  refine ⟨⟨Q,h,v,by omega,fun r m => by rw [z r m];exact w r m⟩,?_,?_⟩
  · intro r m;rw [z r m];exact e r
  intro r m
  apply Beyond.shape p m
  intro n g
  have := (e r).2 n g
  have z := z r (List.mem_filter.mp m).1
  unfold guaranteed at z
  split at z
  · split at z <;> omega
  omega

/-- Works for every allocation of repeated charges supported on the affected blocks. -/
theorem concentratedGap (p : Valid F) (d a : Rate) (e : ∀ r, ExactSaving F r (d r))
    (count : (blocks.map a).sum = Routes.repeats F)
    (support : ∀ r ∈ blocks, r ∉ affected F → a r = 0)
    (k : Nat) (gap : F.length + k * (affected F).length < 88 + Routes.absent F) :
    ∃ r ∈ affected F, d r + k < a r := by
  apply Classical.byContradiction;intro none
  have u (L : List Nat) (sub : L ⊆ blocks) : (L.map a).sum ≤ (L.map d).sum +
      k * (L.filter fun i => decide (crosses F i)).length := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp sub
      have b := ih n
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.filter_cons]
      by_cases l : crosses F i
      · rw [if_pos (decide_eq_true l),List.length_cons,Nat.mul_succ]
        have t : a i ≤ d i + k := Nat.le_of_not_gt fun y =>
          none ⟨i,List.mem_filter.mpr ⟨m,decide_eq_true l⟩,y⟩
        omega
      have v := support i m (fun q => l (of_decide_eq_true (List.mem_filter.mp q).2))
      rw [if_neg (fun y => l (of_decide_eq_true y))]
      omega
  have term := u blocks (List.Subset.refl _)
  have := Trail.aggregate p d (fun i => (e i).1)
  have := Routes.balance F
  unfold affected at gap
  omega

theorem allocatedGap (p : Valid F) (k : Nat)
    (gap : F.length + k * (affected F).length < 88 + Routes.absent F) :
    ∃ r ∈ affected F, ∀ n, CanSave F r n → n + k < frequency F r := by
  obtain ⟨d,Q,e,_⟩ := regionMinimum p
  have s (r) (_ : r ∈ blocks) (m : r ∉ affected F) : frequency F r = 0 := by
    unfold frequency
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro i n y
    have z : i = r := beq_iff_eq.mp y
    exact m (z ▸ (Lens.itemize p).2 n)
  obtain ⟨r,m,b⟩ := concentratedGap p d (frequency F) e (sumFrequency p) s k gap
  exact ⟨r,m,fun n a => by have := (e r).2 _ a;omega⟩

#print axioms equalityCase
#print axioms allocatedGap
end
end MC.Cut.Strip.Fold.Triad
