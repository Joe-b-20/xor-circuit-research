import OddMixed
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh

private theorem chooseOddBasis (P : Nib → Prop) (o : ∀ a, P a → parity a) :
    ∃ V : List Nib, (nibSums V).Nodup ∧ V.length ≤ 4 ∧
      (∀ a ∈ V, P a) ∧ (∀ a, P a → a ∈ nibSums V) := by
  let E : List Nib := [1,2,4,8,7,11,13,14]
  let T : List Nib := E.filter fun a => decide (P a)
  obtain ⟨V,sub,nd,cv⟩ := basisNib T id
  rw [List.map_id,List.map_id] at cv
  rw [List.map_id] at nd
  have z : (nibSums V).length ≤ (nibSums [1,2,4,8]).length := by
    apply subLen nd
    intro a _
    exact (show ∀ a : Nib, a ∈ nibSums [1,2,4,8] by native_decide) a
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at z
  refine ⟨V,nd,z,fun a m => of_decide_eq_true (List.mem_filter.mp (sub.subset m)).2,?_⟩
  intro a h
  have m : a ∈ E := (show ∀ v : Nib, parity v → v ∈ E by unfold E;native_decide) a (o a h)
  exact cv (List.mem_filter.mpr ⟨m,decide_eq_true h⟩)

/-- The actual odd differences admit an independent basis losing at most
    one dimension for each even high-only occurrence. -/
theorem conflictBasis (p : Valid F) (d : (F.filter highOnly).length ≤ 6) :
    ∃ V : List Nib, (nibSums V).Nodup ∧ V.length ≤ 4 ∧
      4 ≤ (evens F).length + V.length ∧ 8 ≤ (F.filter highOnly).length + V.length ∧
      (∀ a ∈ V, ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = a) ∧
      (∀ x y, Conflict F x y → nib 7 x ^^^ nib 7 y ∈ nibSums V) := by
  let P := fun a => ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = a
  have o : ∀ a, P a → parity a := by
    rintro a ⟨x,y,w,rfl⟩
    exact w.different
  obtain ⟨V,n,v,c,b⟩ := chooseOddBasis P o
  have cov (x y) (w : Conflict F x y) := b _ ⟨x,y,w,rfl⟩
  have lo := conflictRank p d V cov
  have := extra p
  exact ⟨V,n,v,lo,by omega,c,cov⟩

/-- At twelve helpers and four high-only gates, an isolated side has
    four independent odd directions. Each gives a five-helper projection
    of this side whose helper gates come from the original witnesses. -/
theorem isolatedBoundary (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 12) (s : Triple.Pair i j)
    (m : (M F i j).length = 0) :
    (F.filter (own j)).length = 6 ∧
    ∃ V : List Nib, (nibSums V).Nodup ∧ V.length = 4 ∧
      ∀ a ∈ V, pairedOn F i a ∧
        ∃ G e, Valid G ∧ nib 7 e = a ∧
          (G.filter Triple.helper).Sublist ((F.filter Triple.helper).map (imageOf e)) ∧
          (M G i j).length = 0 ∧ (G.filter (own j)).length = 5 := by
  have sr : Triple.Pair j i := s.symm.imp And.symm And.symm
  have h := size F s
  have k := size F sr
  have u := isolatedSix p (by omega) s m
  have v := isolatedSix p (by omega) sr (by omega)
  have own6 : (F.filter (own j)).length = 6 := by omega
  have o : ∀ a, pairedOn F i a → parity a := by
    rintro a ⟨x,y,w,_,rfl⟩
    exact w.different
  obtain ⟨V,nd,vl,c,b⟩ := chooseOddBasis _ o
  have lo := isolatedRank p (by omega) s (isolatedOf p s m) V b
  have := extra p
  refine ⟨own6,V,nd,by omega,?_⟩
  intro a ma
  obtain ⟨G,e,q,r,t,z,l,f⟩ := isolatedShift p s m (c a ma)
  exact ⟨c a ma,G,e,q,r,t,z,by omega⟩

#print axioms conflictBasis
#print axioms isolatedBoundary
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
