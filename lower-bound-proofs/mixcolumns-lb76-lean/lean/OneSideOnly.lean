import RarePure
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
theorem twice (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (a : hasPair F 3) (b : hasPair F 0)
    (u : (F.filter (own 3)).length = 1) (v : (F.filter (own 0)).length = 1) :
    (M F 0 3).length ≤ (mixKeys F).length := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  obtain ⟨x,y,w,k⟩ := a
  obtain ⟨G,q⟩ := cutAt p n w
  have l := q.strict (ownTag 3) (by rw [ownTagMem s,k];rfl)
  unfold tally at l
  rw [ownTagEq s] at l
  have m : (P G 0 3).length = 0 := by
    rw [P,List.length_map]
    have := pureLeOwn s G
    omega
  have left := unitScore q.valid s m (mixKeys F) Prod.fst Prod.snd
    (fun g m => ⟨_,q.keyBack g m,rfl,rfl⟩)
  obtain ⟨x,y,w,k⟩ := b
  obtain ⟨H,r⟩ := cutAt p n w
  have l := r.strict (ownTag 0) (by rw [ownTagMem t,k];rfl)
  unfold tally at l
  rw [ownTagEq t] at l
  have m : (P H 3 0).length = 0 := by
    rw [P,List.length_map]
    have := pureLeOwn t H
    omega
  have right := unitScore r.valid t m (mixKeys F) Prod.snd Prod.fst (by
    intro g mg
    have e : g ∈ M H 0 3 := by
      simp only [M,List.mem_filter,Bool.and_eq_true] at mg ⊢
      exact ⟨mg.1,⟨mg.2.1.1,mg.2.2⟩,mg.2.1.2⟩
    exact ⟨_,r.keyBack g e,rfl,rfl⟩)
  have := unitNine _ _ _ left right
  have := size F s
  omega

theorem pureRankSignals (p : Valid F) 
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j)
    (alt : ∃ u v, Conflict F u v ∧ nib j u ≠ 0) :
    ∃ L : List Nib, L.length ≤ (if hasPair F j then 1 else 0) ∧
    ∀ x y, Conflict F x y → nib j x = 0 → nib 7 x ^^^ nib 7 y ∈ L := by
  by_cases m : hasPair F j
  · have one : (F.filter (own j)).length = 1 := by
      obtain ⟨x,y,w,z⟩ := m
      exact rarePure p alt n s w z
    let T := (F.filter (own j)).map (fun g => residual (val g))
    have h : T.length = 1 := by simp only [T,List.length_map,one]
    have src (x) (m : x ∈ wires F) (u : act x) (z : nib j x = 0) : residual x ∈ 0 :: T := by
      by_cases k : residual x = 0
      · simp [k]
      obtain ⟨g,t,a,b,c⟩ := residualSource p m u k
      obtain ⟨mg,hg⟩ := List.mem_filter.mp t
      have e : nib j (val g) = 0 := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact b.trans z
        exact a.trans z
      have v : g ∈ F.filter (own j) :=
        List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨hg,beq_iff_eq.mpr e⟩⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,v,by simp [residual,a,b,c]⟩)
    refine ⟨crossDiff T,by rw [if_pos m];exact Nat.le_trans (pureCap T (by omega)) (by omega),?_⟩
    intro x y w z
    have y0 : nib j y = 0 := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact w.three.symm.trans z
      exact w.zero.symm.trans z
    have r : nib 7 x ^^^ nib 7 y = residual x ^^^ residual y := by
      unfold residual
      rw [w.zero,w.three]
      bv_decide
    have o := w.different
    rw [r] at o ⊢
    exact crossMem (src x w.left w.ax z) (src y w.right w.ay y0) o
  exact ⟨[],Nat.zero_le _,fun _ _ w z => (m ⟨_,_,w,z⟩).elim⟩


theorem oneSideOnly (p : Valid F) (d : (F.filter highOnly).length ≤ 5)
    (n : (F.filter Triple.helper).length ≤ 11) :
    (∀ x y, Conflict F x y → nib 3 x = 0) ∨ (∀ x y, Conflict F x y → nib 0 x = 0) := by
  apply Classical.byContradiction
  intro bad
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have alt (i) (a : ¬∀ x y, Conflict F x y → nib i x = 0) :
      ∃ x y, Conflict F x y ∧ nib i x ≠ 0 := by
    exact Classical.byContradiction fun h =>
      a fun x y w => Classical.byContradiction fun k => h ⟨x,y,w,k⟩
  have l := alt 3 (fun h => bad (.inl h))
  have r := alt 0 (fun h => bad (.inr h))
  obtain ⟨A,a,f⟩ := pureRankSignals p n s l
  obtain ⟨B,b,g⟩ := pureRankSignals p n t r
  obtain ⟨C,c,h⟩ := keyedCap (M F 0 3) bothLow (fun u => nib 7 (val u))
  have cov : ∀ x y, Conflict F x y → nib 7 x ^^^ nib 7 y ∈ nibSums (A ++ B ++ C) := by
    intro x y w
    apply nibIncl
    by_cases z : nib 3 x = 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (f x y w z))))
    by_cases k : nib 0 x = 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (g x y w k))))
    obtain ⟨i,mi,j,mj,_,e,r,a,b⟩ := mixedSourcePair p w.left w.right w.ax w.ay
      w.zero w.three w.different k z
    have q := h i mi j mj (e.trans r.symm)
    rw [a,b] at q
    exact List.mem_append.mpr (.inr (q w.different))
  have lo := conflictRank p (by omega) _ cov
  rw [List.length_append,List.length_append] at lo
  have := extra p
  let K := (mixKeys F).length
  let M' := (M F 0 3).length
  change 4 * C.length ≤ (M' - K + 1)^2 at c
  have q : 3 ≤ A.length + B.length + C.length := by omega
  have cost (m : Nat) (u : M' ≤ K + m) : 4*C.length ≤ (m+1)*(m+1) := by
    rw [Nat.pow_two] at c
    exact Nat.le_trans c (Nat.mul_le_mul (by omega) (by omega))
  by_cases left : hasPair F 3
  · rw [if_pos left] at a
    by_cases right : hasPair F 0
    · rw [if_pos right] at b
      have u : (F.filter (own 3)).length = 1 := by
        obtain ⟨x,y,w,z⟩ := left
        exact rarePure p l n s w z
      have v : (F.filter (own 0)).length = 1 := by
        obtain ⟨x,y,w,z⟩ := right
        exact rarePure p r n t w z
      have := cost 0 (twice p n left right u v)
      omega
    rw [if_neg right] at b
    have := cost 1 (consumed p d n s left)
    omega
  rw [if_neg left] at a
  by_cases right : hasPair F 0
  · rw [if_pos right] at b
    have := cost 1 (consumed p d n t right)
    omega
  rw [if_neg right] at b
  obtain ⟨x,y,w,_⟩ := l
  obtain ⟨G,z⟩ := cutAt p n w
  have u := projectedRoom p d n w z
  have v := z.mono (ownTag 3)
  have k := z.mono (ownTag 0)
  unfold tally at v k
  rw [ownTagEq s] at v
  rw [ownTagEq t] at k
  have x := size F s
  have := cost 2 (by unfold M' K;omega)
  omega
#print axioms oneSideOnly
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
