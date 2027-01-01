import High95
import Strong235
import Last237
import Last357
import Complete95
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Bridge Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

def eightSets : List (List Nat) :=
  [[0,2,3],[0,3,5],[0,3,6],[0,3,7],[0,5,6],[0,5,7],[0,6,7],[3,6,7]]
private theorem threePicked (n : (affected F).length = 3) :
    ∃ r ∈ blocks, ∃ s ∈ blocks, ∃ k ∈ blocks, affected F = [r,s,k] ∧ [r,s,k].Nodup := by
  have d : (affected F).Nodup := (show blocks.Nodup by decide).filter _
  have a : affected F ⊆ blocks := fun _ m => (List.mem_filter.mp m).1
  match h : affected F with
  | [r,s,k] =>
    rw [h] at d a
    exact ⟨r,a (by simp),s,a (by simp),k,a (by simp),rfl,d⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at n

theorem narrowPaid (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3) (s : Saturated F) :
    matchesSet (affected F) eightSets := by
  have table : ∀ i ∈ blocks, ∀ j ∈ blocks, ∀ k ∈ blocks, [i,j,k].Nodup →
      (0 ∈ [i,j,k] ∨ 3 ∈ [i,j,k]) →
      ¬[i,j,k] ⊆ [2,3,6] ∧ ¬[i,j,k] ⊆ [0,2,5] ∧ ¬[i,j,k] ⊆ [0,2,6] →
      ¬[i,j,k] ⊆ [2,3,7] → ¬[i,j,k] ⊆ [3,5,7] →
      ¬[i,j,k] ⊆ [2,3,5] → ¬[i,j,k] ⊆ [0,2,7] → ¬[i,j,k] ⊆ [3,5,6] → matchesSet [i,j,k] eightSets := by native_decide
  obtain ⟨i,a,j,b,k,d,e,nd⟩ := threePicked n
  have t := mustCross p (by omega)
  have u := excluded p (by omega)
  rw [e] at t u ⊢
  apply table i a j b k d nd t u
  · intro w;rw [←e] at w;have := last237 p w;omega
  · intro w;rw [←e] at w;have := last357 p w;omega
  · intro w;rw [←e] at w;have := last235Strong p w;omega
  · intro w;rw [←e] at w;have := Core.no027 p s w;omega
  · intro w;rw [←e] at w;have := Core.no356 p s w;omega


def Straight95 (F : List Gate) : Prop :=
  F.length = 77 ∧ (branchBlocks F).length = 0 ∧ ¬Supplied F ∧
    (∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q = 89 ∧
      (∀ R : Bundle.Plan, R.root = F → Bundle.Valid R → 89 ≤ Bundle.totalCost R) ∧
      ∀ r ∈ blocks, amountIn r (Routes.size F) = guaranteed F r + amountIn r (Bundle.size Q)) ∧
    ∀ r ∈ blocks, ExactSaving F r (guaranteed F r)

theorem straightPrice (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 95)
    (n : (affected F).length = 3) (z : (branchBlocks F).length = 0) : Straight95 F := by
  have im := Drop.noStraight p l n z
  have g : F.length = 77 := by
    apply Classical.byContradiction;intro h
    have := (Drop.shape95 p (by omega) c).2.1
    omega
  obtain ⟨d,Q,e,h,v,a,o,w⟩ := regionMinimum p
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
  have m : Bundle.totalCost Q = 89 := by
    apply Classical.byContradiction;intro j
    exact im (supplyAt88 p v h (by omega))
  have y := force blocks (by omega)
  exact ⟨g,z,im,⟨Q,h,v,m,fun R i b => m ▸ o R i b,fun r i => by rw [y r i];exact w r i⟩,
    fun r i => by rw [y r i];exact e r⟩

def Edge95 (F : List Gate) :=
  (affected F).length = 3 ∧ Rich F ∧
    (((branchBlocks F).length = 1 ∧ Saturated F ∧ matchesSet (affected F) eightSets) ∨ Straight95 F)

theorem edge95 (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 95) : Edge95 F := by
  have v := Trail.pressure p
  have u := spread77 p l
  have n : (affected F).length = 3 := by omega
  refine ⟨n,Bridge.richExtra p (by omega),?_⟩
  by_cases z : (branchBlocks F).length = 0
  · exact .inr (straightPrice p l c n z)
  have q := equalityCase p (by omega)
  exact .inl ⟨by omega,q,narrowPaid p l n q⟩
#print axioms edge95
end
end MC.Cut.Strip.Fold.Triad.Physical
