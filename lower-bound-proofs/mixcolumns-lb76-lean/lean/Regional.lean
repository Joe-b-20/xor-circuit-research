import TwoMore
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 4000000
noncomputable section
variable {F : List Gate} {r : Nat}

private theorem largest {P : Nat → Prop} (n : Nat) (base : P 0) :
    ∃ k, P k ∧ ∀ m, m ≤ n → P m → m ≤ k := by
  induction n with
  | zero => exact ⟨0,base,fun m h _ => h⟩
  | succ n ih =>
    by_cases a : P (n+1)
    · exact ⟨n+1,a,fun m h _ => h⟩
    obtain ⟨k,h,y⟩ := ih
    exact ⟨k,h,fun m b w => y m (by have : m ≠ n+1 := fun e => a (e ▸ w);omega) w⟩

theorem bestAt (p : Valid F) (r : Nat) : ∃ k, ExactSaving F r k := by
  have z := Trail.shrink (floorIn p r) (Nat.zero_le _)
  obtain ⟨k,h,v⟩ := largest (P:=CanSave F r) (amountIn r (Routes.size F)) z
  refine ⟨k,h,fun m w => v m ?_ w⟩
  obtain ⟨_,_,_,b⟩ := w
  omega

theorem priceAt {k : Nat} (e : ExactSaving F r k) {P : Bundle.Plan}
    (h : P.root = F) (v : Bundle.Valid P) :
    amountIn r (Routes.size F) ≤ k + amountIn r (Bundle.size P) := by
  have a := e.1
  obtain ⟨Q,_,_,w⟩ := a
  apply Nat.le_of_not_gt
  intro less
  have := e.2 (k+1) ⟨P,h,v,by omega⟩
  omega

theorem priceAll {d : Rate} (e : ∀ r, ExactSaving F r (d r)) {P : Bundle.Plan}
    (h : P.root = F) (v : Bundle.Valid P) :
    routedCost F ≤ Bundle.totalCost P + (blocks.map d).sum := by
  have b (L : List Nat) :
      (L.map fun r => amountIn r (Routes.size F)).sum ≤
      (L.map d).sum + (L.map fun r => amountIn r (Bundle.size P)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons]
      have := priceAt (e i) h v
      omega
  have a := b blocks
  rw [Trail.account,Trail.account] at a
  unfold routedCost Bundle.totalCost
  rw [h]
  omega

/-- Every separate optimum can be realized simultaneously at the same root. -/
theorem regionMinimum (p : Valid F) :
    ∃ (d : Rate) (Q : Bundle.Plan), (∀ r, ExactSaving F r (d r)) ∧ Q.root = F ∧
      Bundle.Valid Q ∧ routedCost F = Bundle.totalCost Q + (blocks.map d).sum ∧
      (∀ R : Bundle.Plan, R.root = F → Bundle.Valid R → Bundle.totalCost Q ≤ Bundle.totalCost R) ∧
      (∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size Q)) := by
  let d := fun r => Classical.choose (bestAt p r)
  have e (r) : ExactSaving F r (d r) := Classical.choose_spec (bestAt p r)
  obtain ⟨Q,h,v,t⟩ := Beyond.aggregatePlan p d (fun r => (e r).1)
  have y := priceAll e h v
  refine ⟨d,Q,e,h,v,by omega,fun R a b => ?_,?_⟩
  · have := priceAll e a b;omega
  have eq : (blocks.map (fun r => amountIn r (Routes.size F))).sum =
      (blocks.map d).sum + (blocks.map (fun r => amountIn r (Bundle.size Q))).sum := by
    rw [Trail.account,Trail.account]
    unfold routedCost Bundle.totalCost at y t
    rw [h] at y t;omega
  have pick (L : List Nat) (a : (L.map (fun r => amountIn r (Routes.size F))).sum =
      (L.map d).sum + (L.map (fun r => amountIn r (Bundle.size Q))).sum) :
      ∀ r ∈ L, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size Q) := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have b (K : List Nat) :
          (K.map (fun r => amountIn r (Routes.size F))).sum ≤
          (K.map d).sum + (K.map (fun r => amountIn r (Bundle.size Q))).sum := by
        induction K with
        | nil => simp
        | cons j K w =>
          simp only [List.map_cons,List.sum_cons]
          have := priceAt (e j) h v;omega
      have := b L
      have := priceAt (e i) h v
      simp only [List.map_cons,List.sum_cons] at a
      intro r m
      rcases List.mem_cons.mp m with rfl|g
      · omega
      exact ih (by omega) r g
  exact pick blocks eq
end
end MC.Cut.Strip.Fold.Triad
