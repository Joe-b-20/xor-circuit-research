import OneDemand
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

open MC.Bipolar (distinctKeys scored)
open Shear

private theorem fitsOne (F : List Gate) (i j : Nat) (n : (P F i j).length ≤ 1) :
    ∃ x, P F i j ⊆ [x] ∧ x ∉ MC.Side.base ++ MC.Side.targets := by
  by_cases q : (P F i j).length = 0
  · exact ⟨5,by rw [List.length_eq_zero_iff.mp q];simp,by decide⟩
  obtain ⟨x,u⟩ := List.length_eq_one_iff.mp (show (P F i j).length = 1 by omega)
  refine ⟨x,by rw [u];exact List.Subset.refl _,?_⟩
  have e : x ∈ P F i j := by rw [u];simp
  obtain ⟨g,w,rfl⟩ := List.mem_map.mp e
  have h := (List.mem_filter.mp w).2
  simp only [pureHelper,aux,Bool.and_eq_true,Bool.not_eq_true'] at h
  intro m
  have b := List.contains_iff_mem.mpr m
  rw [h.1.2] at b;contradiction

theorem swapMixed (F : List Gate) (i j : Nat) : M F i j = M F j i := by
  apply List.filter_congr
  intro g _
  simp only [Bool.and_assoc,Bool.and_comm (nib i (val g) != 0) (nib j (val g) != 0)]

private theorem demandSide (p : Valid F) (s : Triple.Pair i j) (n : (P F i j).length ≤ 1)
    {U : List (Nib × Nib)} (f b : Nib × Nib → Nib)
    (a : ∀ g ∈ M F i j, ∃ v ∈ U, f v = sideLow i g ∧ b v = sideLow j g)
    (nz : ∀ u ∈ U, f u ≠ 0) (l : U.length ≤ 7) :
    5 ≤ (distinctKeys f U).length ∧
    18 ≤ 2 * (distinctKeys f U).length + (U.length - (distinctKeys b U).length + 1) *
      (U.length - (distinctKeys b U).length) := by
  obtain ⟨x,k,z⟩ := fitsOne F i j n
  apply fiveNine f b z _ nz l
  intro t w
  rcases neededScore p s k z t w with ⟨g,y,rfl⟩ | ⟨g,y,h,r,u,rfl⟩
  · obtain ⟨v,m,d,_⟩ := a g y
    exact .inl ⟨v,m,d⟩
  obtain ⟨v,m,d,e⟩ := a g y
  obtain ⟨q,l,j,t⟩ := a h r
  exact .inr ⟨v,m,q,l,e.trans (u.trans t.symm),by rw [d,j]⟩

private theorem oneBound {a b n : Nat} (h : n ≤ 7) (w : a ≤ n) (q : 5 ≤ b)
    (p : 18 ≤ 2*a + (n-b+1)*(n-b)) : 6 ≤ a ∧ b ≤ 5 := by
  have := Nat.mul_le_mul (show n-b+1 ≤ 3 by omega) (show n-b ≤ 2 by omega)
  refine ⟨by omega,?_⟩
  apply Nat.le_of_not_gt;intro t
  have := Nat.mul_le_mul (show n-b+1 ≤ 2 by omega) (show n-b ≤ 1 by omega)
  omega

/-- A single pure helper per side cannot cover the twelve input and
target labels with only seven distinct mixed low pairs. -/
theorem sevenSmall (p : Valid F) (a : (P F 0 3).length ≤ 1) (b : (P F 3 0).length ≤ 1)
    {L : List (Nib × Nib)} (m : (M F 0 3).map (fun g => lowKey (val g)) ⊆ L)
    (d : L.length ≤ 7) : False := by
  let U := L.filter fun v => v.1 != 0 && v.2 != 0
  have keep (g : Gate) (w : g ∈ M F 0 3) : lowKey (val g) ∈ U := by
    obtain ⟨t,r⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp w).2
    exact List.mem_filter.mpr ⟨m (List.mem_map_of_mem w),
      Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp t).2,r⟩⟩
  have nz (u : Nib × Nib) (h : u ∈ U) : u.1 ≠ 0 ∧ u.2 ≠ 0 := by
    simpa using (List.mem_filter.mp h).2
  have l : U.length ≤ 7 := Nat.le_trans (List.length_filter_le _ _) d
  obtain ⟨n0,q0⟩ := demandSide p (.inl ⟨rfl,rfl⟩) a Prod.fst Prod.snd
    (fun g w => ⟨_,keep g w,rfl,rfl⟩) (fun _ h => (nz _ h).1) l
  obtain ⟨n3,q3⟩ := demandSide p (.inr ⟨rfl,rfl⟩) b Prod.snd Prod.fst
    (fun g w => ⟨_,keep g (by rw [swapMixed];exact w),rfl,rfl⟩) (fun _ h => (nz _ h).2) l
  have := oneBound l (MC.Bipolar.length _ _) n3 q0
  have := oneBound l (MC.Bipolar.length _ _) n0 q3
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap

