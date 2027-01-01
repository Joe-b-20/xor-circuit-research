import NoMix
import Retain
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh

/-- High-only wires of even parity are accounted for by the even labels.
    Any other exchange with an active wire gives a conflict. -/
theorem conflictSpan (p : Valid F) (V : List Nib)
    (cov : ∀ x y, Conflict F x y → nib 7 x ^^^ nib 7 y ∈ nibSums V) :
    ([3,6,12] : List Nib) ⊆ nibSums (evens F ++ V) := by
  have span (x : Mask) (m : x ∈ wires F) : act x → nib 7 x ∈ nibSums (evens F ++ V) := by
    apply ancestors (P:=fun y => act y → nib 7 y ∈ nibSums (evens F ++ V)) p.ok.1 _ _ m
    · intro y v _ u
      have test : inputs.all fun a => decide (act a → nib 7 a = 0) := by native_decide
      rw [(of_decide_eq_true (List.all_eq_true.mp test _ v)) u]
      exact nibZero _
    intro g v l r u
    obtain ⟨ga,gb⟩ := Flow.parents p v
    have gv : val g ∈ wires F := tailVal (List.mem_map_of_mem v)
    have pair (y z : Mask) (my : y ∈ wires F) (mz : z ∈ wires F) (e : y ^^^ z = val g)
        (ya : act y = false) : nib 7 y ∈ nibSums (evens F ++ V) := by
      by_cases o : odd y = false
      · exact nibClosure (L:=evens F) (fun _ h => nibIncl (List.mem_append.mpr (.inl h)))
          (known p my ya o)
      have w : nib 7 z ^^^ nib 7 (val g) = nib 7 y := by rw [←e,nibXor];bv_decide
      have h : act z ∧ nib 0 z = nib 0 (val g) ∧ nib 3 z = nib 3 (val g) := by
        unfold act stripe at ya u
        unfold act stripe nib
        bv_decide
      have a : Conflict F z (val g) :=
        ⟨mz,gv,h.1,u,h.2.1,h.2.2,by rw [w];simpa [odd] using o⟩
      rw [←w]
      exact nibClosure (L:=V) (fun _ h => nibIncl (List.mem_append.mpr (.inr h))) (cov _ _ a)
    rw [val,nibXor]
    apply nibAdd
    · by_cases a : act g.1
      · exact l a
      exact pair _ _ ga gb rfl (by simpa using a)
    by_cases b : act g.2
    · exact r b
    exact pair _ _ gb ga (BitVec.xor_comm _ _) (by simpa using b)
  intro y j
  let T : List Mask := [row 0,row 8,row 16]
  have t : [3,6,12] ⊆ T.map (nib 7) := by unfold T;native_decide
  have test : T.all fun y => decide (y ∈ outputs ∧ act y) := by unfold T;native_decide
  obtain ⟨z,e,rfl⟩ := List.mem_map.mp (t j)
  obtain ⟨a,b⟩ := of_decide_eq_true (List.all_eq_true.mp test _ e)
  exact span _ (p.ok.2 _ a) b

theorem conflictHi (p : Valid F) (d : (F.filter highOnly).length ≤ 6) :
    ∃ x y, Conflict F x y := by
  apply Classical.byContradiction
  intro no
  have inc := conflictSpan p [] (fun x y w => (no ⟨x,y,w⟩).elim)
  rw [List.append_nil] at inc
  have h := subLen (by decide : (nibSums [3,6,12]).Nodup) (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  change 3 ≤ (evens F).length at h
  have := extra p
  omega

theorem conflictRank (p : Valid F) (d : (F.filter highOnly).length ≤ 6) (V : List Nib)
    (cov : ∀ x y, Conflict F x y → nib 7 x ^^^ nib 7 y ∈ nibSums V) :
    4 ≤ (evens F).length + V.length := by
  obtain ⟨x,y,w⟩ := conflictHi p d
  let a := nib 7 x ^^^ nib 7 y
  have av := cov _ _ w
  have nd : (nibSums [a,3,6,12]).Nodup := (show ∀ k : Nib, parity k →
    (nibSums [k,3,6,12]).Nodup by native_decide) a w.different
  have inc : [a,3,6,12] ⊆ nibSums (evens F ++ V) := List.cons_subset.mpr
    ⟨nibClosure (L:=V) (fun _ h => nibIncl (List.mem_append.mpr (.inr h))) av,
      conflictSpan p V cov⟩
  have h := subLen nd (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),List.length_append] at h
  exact h

theorem fourOddMixed (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (n : (F.filter Triple.helper).length ≤ 11) : 4 ≤ (M F 0 3).length := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  obtain ⟨x,y,w⟩ := conflictHi p d
  obtain ⟨G,q⟩ := cutAt p n w
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (oddMixed p d n)
  obtain ⟨h,mh,_⟩ := q.keepNib p n w s m
  have a := fourOfMixed q.valid s q.cost (List.length_pos_of_mem mh)
  let C := fun (a b : Nib) => a != 0 && b != 0
  have eq (L : List Gate) : tally L C = (M L 0 3).length := by
    unfold tally tagged M
    simp [C,Bool.and_assoc]
  have b := q.mono C
  rw [eq,eq] at b
  omega

#print axioms conflictRank
#print axioms fourOddMixed
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
