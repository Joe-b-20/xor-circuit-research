import RawUnit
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
def twelveLabels := unitNibs ++ lowTargets

theorem unitScore (p : Valid F) (s : Triple.Pair i j) (a : (P F i j).length = 0)
    {α : Type} (U : List α) (f b : α → Nib)
    (c : ∀ h ∈ M F i j, ∃ v ∈ U, f v = nib i (val h) ∧ b v = nib j (val h)) :
    ∀ t ∈ twelveLabels, scored f b U t := by
  intro t m
  rcases List.mem_append.mp m with v|v
  · rcases rawUnit p s a _ v with ⟨g,h,k⟩|⟨g,h,r,q,e,k⟩
    · obtain ⟨x,u,l,_⟩ := c _ h
      exact .inl ⟨x,u,l.trans k⟩
    obtain ⟨x,u,l,w⟩ := c _ h
    obtain ⟨y,n,d,z⟩ := c _ q
    exact .inr ⟨x,u,y,n,w.trans (e.trans z.symm),by rw [l,d];exact k⟩
  have all : lowTargets ⊆ MC.Side.targets.map (fun v => v.extractLsb' 0 4) := by native_decide
  obtain ⟨z,w,rfl⟩ := List.mem_map.mp (all v)
  rcases seedLow z (needsAll p s a w) with ⟨g,h,k⟩|⟨g,h,r,q,e,k⟩
  · obtain ⟨x,u,l,_⟩ := c _ h
    exact .inl ⟨x,u,l.trans k⟩
  obtain ⟨x,u,l,w⟩ := c _ h
  obtain ⟨y,n,d,z⟩ := c _ q
  exact .inr ⟨x,u,y,n,w.trans (e.trans z.symm),by rw [l,d];exact k⟩

theorem unitFive {α : Type} (U : List α) (f b : α → Nib)
    (c : ∀ t ∈ twelveLabels, scored f b U t) :
    5 ≤ (distinctKeys f U).length := by
  let V := distinctKeys f U
  let h : Nib → Nib := fun _ => 0
  have cover : ∀ t ∈ twelveLabels, scored id h V t := by
    intro t m
    rcases c _ m with ⟨g,n,rfl⟩|⟨g,n,r,q,_,e⟩
    · exact .inl ⟨_,MC.Bipolar.mem _ n,rfl⟩
    exact .inr ⟨_,MC.Bipolar.mem _ n,_,MC.Bipolar.mem _ q,rfl,e⟩
  have v : 0 < (distinctKeys h V).length := by
    rcases c 1 (by decide) with ⟨g,n,_⟩|⟨g,n,_⟩ <;>
      exact List.length_pos_of_mem (MC.Bipolar.mem h (MC.Bipolar.mem f n))
  have d := MC.Bipolar.scoredBound id h (T:=twelveLabels) (by decide) (by decide) cover
  rw [show twelveLabels.length = 12 by decide] at d
  have l := MC.Bipolar.length id V
  change 5 ≤ V.length
  apply Nat.le_of_not_gt
  intro e
  have u : (V.length - (distinctKeys h V).length + 1) * (V.length - (distinctKeys h V).length) ≤
      4*3 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem unitNine {α : Type} (U : List α) (f b : α → Nib)
    (c : ∀ t ∈ twelveLabels, scored f b U t) (e : ∀ t ∈ twelveLabels, scored b f U t) :
    9 ≤ U.length := by
  have r := unitFive U f b c
  have s := unitFive U b f e
  have l := MC.Bipolar.length b U
  have d := MC.Bipolar.scoredBound f b (T:=twelveLabels) (by decide) (by decide) c
  have g := MC.Bipolar.scoredBound b f (T:=twelveLabels) (by decide) (by decide) e
  rw [show twelveLabels.length = 12 by decide] at d g
  apply Nat.le_of_not_gt
  intro k
  have u : (U.length - (distinctKeys b U).length + 1) * (U.length - (distinctKeys b U).length) ≤
      4*3 := Nat.mul_le_mul (by omega) (by omega)
  have v : (U.length - (distinctKeys f U).length + 1) * (U.length - (distinctKeys f U).length) ≤
      3*2 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem allMixedTwelve (p : Valid F) (a : (P F 0 3).length = 0)
    (b : (P F 3 0).length = 0) : 12 ≤ (F.filter Triple.helper).length := by
  obtain ⟨U,h,k⟩ := injectCount p a b
  have first := unitScore p (.inl ⟨rfl,rfl⟩) a U Prod.fst Prod.snd
    (fun g m => ⟨_,h (List.mem_map_of_mem m),rfl,rfl⟩)
  have second := unitScore p (.inr ⟨rfl,rfl⟩) b U Prod.snd Prod.fst (by
    intro g m
    have u : g ∈ M F 0 3 := by
      simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
      exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
    exact ⟨_,h (List.mem_map_of_mem u),rfl,rfl⟩)
  have := unitNine U Prod.fst Prod.snd first second
  have := threeInject p
  have := pureSize F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  omega

#print axioms allMixedTwelve
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
