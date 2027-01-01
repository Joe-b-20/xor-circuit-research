import ColumnLimit
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

open MC.Bipolar (distinctKeys scored)
open Shear
variable {U : List (Nib × Nib)}

private theorem nineNeeded (F : List Gate) (s : Triple.Pair i j) (n : (P F i j).length ≤ 1)
    (ax : ∀ x ∈ wires F, lowKey x ≠ (0,0) → (nib 0 x = 0 ∨ nib 3 x = 0) → lowKey x ∈ axes) :
    ∃ x, P F i j ⊆ [x] ∧ x ∉ MC.Side.base ++ MC.Side.targets ∧ 9 ≤ (Shear.needed x).length := by
  by_cases q : (P F i j).length = 0
  · exact ⟨1#8 ^^^ 16#8,by rw [List.length_eq_zero_iff.mp q];simp,by decide,by native_decide⟩
  obtain ⟨x,u⟩ := List.length_eq_one_iff.mp (show (P F i j).length = 1 by omega)
  refine ⟨x,by rw [u];exact List.Subset.refl _,?_⟩
  have e : x ∈ P F i j := by rw [u];simp
  obtain ⟨g,w,rfl⟩ := List.mem_map.mp e
  obtain ⟨m,d⟩ := List.mem_filter.mp w
  obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp d
  have h := (Bool.and_eq_true_iff.mp a).2
  have nb : face i (val g) ∉ MC.Side.base ++ MC.Side.targets := by
    intro v;rw [List.contains_iff_mem.mpr v] at h;contradiction
  have nz : nib i (val g) ≠ 0 := by
    intro t;apply nb;rw [face,t]
    exact List.mem_append.mpr (.inl ((show ∀ t : Nib, t ++ (0 : Nib) ∈ MC.Side.base by native_decide) _))
  have r := beq_iff_eq.mp z
  have token := ax _ (tailVal (List.mem_map_of_mem m))
  have v : nib i (val g) ∈ twelveLabels := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have e := token (fun h => nz (Prod.mk.inj h).1) (.inr r)
      exact (show ∀ p ∈ axes, p.1 ≠ 0 → p.1 ∈ twelveLabels by native_decide) _ e nz
    have e := token (fun h => nz (Prod.mk.inj h).2) (.inl r)
    exact (show ∀ p ∈ axes, p.2 ≠ 0 → p.2 ∈ twelveLabels by native_decide) _ e nz
  exact ⟨nb,(show ∀ t : MC.Side.Val, t ∉ MC.Side.base ++ MC.Side.targets →
    t.extractLsb' 0 4 ∈ twelveLabels → 9 ≤ (Shear.needed t).length by native_decide)
      _ nb (by rwa [show (face i (val g)).extractLsb' 0 4 = nib i (val g) by unfold face;bv_decide])⟩

private theorem noOriented (p : Valid F) (s : Triple.Pair i j) (n : (P F i j).length ≤ 1)
    (ax : ∀ x ∈ wires F, lowKey x ≠ (0,0) → (nib 0 x = 0 ∨ nib 3 x = 0) → lowKey x ∈ axes)
    (nd : U.Nodup) (l : U.length ≤ 8)
    (f : (distinctKeys Prod.fst U).length ≤ (distinctKeys Prod.snd U).length)
    (nz : ∀ u ∈ U, u.1 ≠ 0)
    (cv : ∀ g ∈ M F i j, (sideLow i g,sideLow j g) ∈ U) : False := by
  obtain ⟨x,k,q,d⟩ := nineNeeded F s n ax
  apply noSmallSide q d nd l f nz
  · intro t w
    rcases neededScore p s k q t w with ⟨g,m,rfl⟩|⟨g,m,h,n,u,rfl⟩
    · exact .inl ⟨_,cv g m,rfl⟩
    exact .inr ⟨_,cv g m,_,cv h n,u,rfl⟩
  intro t w
  rcases neededStrong p s k q t w with ⟨g,m,h,n,rfl⟩|⟨g,m,h,n,rfl,u,b⟩
  · exact .inl ⟨_,cv g m,_,cv h n,rfl⟩
  exact .inr ⟨_,cv g m,_,cv h n,rfl,u,b⟩

private theorem swapD (U : List (Nib × Nib)) :
    distinctKeys Prod.fst (U.map Prod.swap) = distinctKeys Prod.snd U ∧
    distinctKeys Prod.snd (U.map Prod.swap) = distinctKeys Prod.fst U := by
  induction U with
  | nil => exact ⟨rfl,rfl⟩
  | cons u U ih =>
    simp only [List.map_cons,distinctKeys,ih.1,ih.2,Prod.fst_swap,Prod.snd_swap]
    trivial

/-- In an unrestricted circuit with at most 27 live gates, no two helpers
can mix the two low stripes, even if they share both low nibbles. -/
theorem oneMixedOnly (p : Valid F) (n : (F.filter Triple.live).length ≤ 27) :
    (M F 0 3).length ≤ 1 := by
  apply Nat.le_of_not_gt
  intro m
  obtain ⟨a,b⟩ := sevenLarge p n m
  obtain ⟨_,_,_,ax,U,nd,t,l,r⟩ := exactEight p n m
  by_cases k : (distinctKeys Prod.fst U).length ≤ (distinctKeys Prod.snd U).length
  · exact noOriented p (.inl ⟨rfl,rfl⟩) a ax nd (by omega) k
      (fun _ m => (r _ m).1) (fun _ m => t (List.mem_map_of_mem m))
  have eq := swapD U
  have d : (U.map Prod.swap).Nodup := List.Pairwise.map Prod.swap (by
    intro x y xy h; exact xy (congrArg Prod.swap h)) nd
  apply noOriented p (.inr ⟨rfl,rfl⟩) b ax d (by rw [List.length_map,l];omega)
      (by rw [eq.1,eq.2];omega)
  · intro x u
    obtain ⟨v,y,rfl⟩ := List.mem_map.mp u
    exact (r _ y).2
  intro g e
  rw [swapMixed] at e
  exact List.mem_map.mpr ⟨lowKey (val g),t (List.mem_map_of_mem e),rfl⟩

end
end MC.Cut.Strip.Fold.Triad.TwoGap

