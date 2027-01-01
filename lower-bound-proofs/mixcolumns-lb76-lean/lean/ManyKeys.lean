import IncidenceScore
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
open MC.Bipolar (distinctKeys scored lowTargets)

theorem incidenceRank (p : Valid F) (s : Triple.Pair i j) {α : Type} (U : List α)
    (f b : α → Nib)
    (c : ∀ h ∈ M F i j, ∃ v ∈ U, f v = nib i (val h) ∧ b v = nib j (val h)) :
    5 - (F.filter (own j)).length ≤ (distinctKeys f U).length := by
  by_cases e : (F.filter (own j)).length = 0
  · have a : (P F i j).length = 0 := by
      rw [P,List.length_map]
      have := pureLeOwn s F
      omega
    exact Nat.le_trans (Nat.sub_le _ _) (unitFive U f b (unitScore p s a U f b c))
  have q := ownLow p s (distinctKeys f U) (by
    intro h m
    obtain ⟨v,t,k,_⟩ := c _ m
    rw [←k];exact nibIncl (MC.Bipolar.mem _ t))
  omega

theorem incidenceBound (a b k r s : Nat) (ha : a ≤ 3) (hb : b ≤ 3)
    (ur : r ≤ k) (us : s ≤ k) (lr : 5-a ≤ r) (ls : 5-b ≤ s)
    (dr : 2 * needScore a ≤ 2*r + (k-s+1)*(k-s))
    (ds : 2 * needScore b ≤ 2*s + (k-r+1)*(k-r)) :
    9 ≤ a+b+k ∨ (a=3 ∧ b=3 ∧ k=2) := by
  by_cases z : 9 ≤ a+b+k
  · exact .inl z
  have check : ∀ a ∈ List.range 4, ∀ b ∈ List.range 4, ∀ k ∈ List.range 9,
      a+b+k ≤ 8 → ∀ r ∈ List.range (k+1), ∀ s ∈ List.range (k+1),
      5-a ≤ r → 5-b ≤ s →
      2 * needScore a ≤ 2*r + (k-s+1)*(k-s) →
      2 * needScore b ≤ 2*s + (k-r+1)*(k-r) → a=3 ∧ b=3 ∧ k=2 := by
    native_decide
  exact .inr (check a (List.mem_range.mpr (by omega)) b (List.mem_range.mpr (by omega))
    k (List.mem_range.mpr (by omega)) (by omega)
    r (List.mem_range.mpr (by omega)) s (List.mem_range.mpr (by omega)) lr ls dr ds)

abbrev mixKeys (F : List Gate) := distinctKeys bothLow (M F 0 3)

theorem manyKeys (p : Valid F) (a : (F.filter (own 3)).length ≤ 3)
    (b : (F.filter (own 0)).length ≤ 3) :
    9 ≤ (F.filter (own 3)).length + (F.filter (own 0)).length + (mixKeys F).length ∨
    ((F.filter (own 3)).length = 3 ∧ (F.filter (own 0)).length = 3 ∧ (mixKeys F).length = 2) := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  let U := mixKeys F
  have left (g : Gate) (m : g ∈ M F 0 3) : bothLow g ∈ U := MC.Bipolar.mem bothLow m
  have right (g : Gate) (m : g ∈ M F 3 0) : bothLow g ∈ U := by
    apply left
    simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
    exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
  exact incidenceBound _ _ _ _ _ a b (MC.Bipolar.length Prod.fst U)
    (MC.Bipolar.length Prod.snd U)
    (incidenceRank p s U Prod.fst Prod.snd (fun g m => ⟨_,left g m,rfl,rfl⟩))
    (incidenceRank p t U Prod.snd Prod.fst (fun g m => ⟨_,right g m,rfl,rfl⟩))
    (incidenceScore p s U Prod.fst Prod.snd (fun g m => ⟨_,left g m,rfl,rfl⟩))
    (incidenceScore p t U Prod.snd Prod.fst (fun g m => ⟨_,right g m,rfl,rfl⟩))

#print axioms manyKeys
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
