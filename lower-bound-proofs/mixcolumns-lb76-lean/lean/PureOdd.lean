import CutAt
import LowRank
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

/-- In an isolated side, high coordinates come from even high-only labels
    and odd transitions between wires with the same active coordinates. -/
def isolated (F : List Gate) (i j : Nat) : Prop :=
  ∀ x ∈ wires F, nib i x ≠ 0 → nib j x = 0

theorem isolatedOf (p : Valid F) (s : Triple.Pair i j) (m : (M F i j).length = 0) :
    isolated F i j := by
  intro x w a
  apply Classical.byContradiction
  intro b
  obtain ⟨g,h,k,r,t⟩ := helperSource p s w a b
  have u : g ∈ M F i j := List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨k,bne_iff_ne.mpr (by rw [r];exact a)⟩,
      bne_iff_ne.mpr (by rw [t];exact b)⟩⟩
  have := List.length_pos_of_mem u
  omega

private theorem pureAct (s : i = 0 ∨ i = 3) (x : Mask) (m : nib i x ≠ 0) : act x := by
  simp only [act,bne_iff_ne,stripe]
  unfold nib at m
  rcases s with rfl|rfl <;> bv_decide

def pairedOn (F : List Gate) (i : Nat) (a : Nib) :=
  ∃ x y, Conflict F x y ∧ nib i x ≠ 0 ∧ nib 7 x ^^^ nib 7 y = a

theorem isolatedSpan (p : Valid F) (s : Triple.Pair i j) (iso : isolated F i j)
    (V : List Nib) (cov : ∀ a, pairedOn F i a → a ∈ nibSums V) :
    ([3,6,12] : List Nib) ⊆ nibSums (evens F ++ V) := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have span (x : Mask) (m : x ∈ wires F) : nib i x ≠ 0 → nib 7 x ∈ nibSums (evens F ++ V) := by
    apply ancestors (P:=fun y => nib i y ≠ 0 → nib 7 y ∈ nibSums (evens F ++ V)) p.ok.1 _ _ m
    · intro y v _ u
      have test : inputs.all fun a => decide (nib i a ≠ 0 → nib 7 a = 0) := by
        rcases si with rfl|rfl <;> native_decide
      rw [(of_decide_eq_true (List.all_eq_true.mp test _ v)) u]
      exact nibZero _
    intro g v l r u
    obtain ⟨ga,gb⟩ := Flow.parents p v
    have gv : val g ∈ wires F := tailVal (List.mem_map_of_mem v)
    have pair (y z : Mask) (my : y ∈ wires F) (mz : z ∈ wires F) (e : y ^^^ z = val g)
        (z0 : nib i y = 0) : nib 7 y ∈ nibSums (evens F ++ V) := by
      have h : nib i z = nib i (val g) := by rw [←e,nibXor,z0];simp
      have nz : nib i z ≠ 0 := by rw [h];exact u
      have j1 := iso _ mz nz
      have j2 := iso _ gv u
      have j0 : nib j y = 0 := by rw [←e,nibXor] at j2;bv_decide
      have yz : nib 0 z = nib 0 (val g) ∧ nib 3 z = nib 3 (val g) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ⟨h,j1.trans j2.symm⟩
        exact ⟨j1.trans j2.symm,h⟩
      have ya : act y = false := by
        simp only [act,bne_eq_false_iff_eq,stripe]
        unfold nib at z0 j0
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
      by_cases o : odd y = false
      · exact nibClosure (L:=evens F) (fun _ h => nibIncl (List.mem_append.mpr (.inl h)))
          (known p my ya o)
      have w : nib 7 z ^^^ nib 7 (val g) = nib 7 y := by rw [←e,nibXor];bv_decide
      have a : pairedOn F i (nib 7 y) :=
        ⟨z,val g,⟨mz,gv,pureAct si z nz,pureAct si _ u,yz.1,yz.2,by rw [w];simpa [odd] using o⟩,nz,w⟩
      exact nibClosure (L:=V) (fun _ h => nibIncl (List.mem_append.mpr (.inr h))) (cov _ a)
    rw [val,nibXor]
    apply nibAdd
    · by_cases a : nib i g.1 = 0
      · exact pair _ _ ga gb rfl a
      exact l a
    by_cases b : nib i g.2 = 0
    · exact pair _ _ gb ga (BitVec.xor_comm _ _) b
    exact r b
  have t : ([3,6,12] : List Nib) ⊆ (outputs.filter (fun x => nib i x != 0)).map (nib 7) := by
    rcases si with rfl|rfl <;> native_decide
  intro y m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (t m)
  obtain ⟨w,h⟩ := List.mem_filter.mp u
  exact span _ (p.ok.2 _ w) (bne_iff_ne.mp h)

theorem isolatedPair (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (s : Triple.Pair i j) (iso : isolated F i j) : ∃ a, pairedOn F i a := by
  apply Classical.byContradiction
  intro no
  have inc := isolatedSpan p s iso [] (fun a m => (no ⟨a,m⟩).elim)
  rw [List.append_nil] at inc
  have h := subLen (by decide : (nibSums [3,6,12]).Nodup) (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at h
  change 3 ≤ (evens F).length at h
  have := extra p
  omega

theorem isolatedRank (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (s : Triple.Pair i j) (iso : isolated F i j)
    (V : List Nib) (cov : ∀ a, pairedOn F i a → a ∈ nibSums V) :
    4 ≤ (evens F).length + V.length := by
  obtain ⟨a,pa⟩ := isolatedPair p d s iso
  have av := cov _ pa
  have o : parity a := by
    obtain ⟨x,y,w,_,rfl⟩ := pa
    exact w.different
  have nd : (nibSums [a,3,6,12]).Nodup := (show ∀ k : Nib, parity k →
    (nibSums [k,3,6,12]).Nodup by native_decide) a o
  have inc : [a,3,6,12] ⊆ nibSums (evens F ++ V) := List.cons_subset.mpr
    ⟨nibClosure (L:=V) (fun _ h => nibIncl (List.mem_append.mpr (.inr h))) av,
      isolatedSpan p s iso V cov⟩
  have h := subLen nd (nibClosure inc)
  rw [nibSize,nibSize,Nat.pow_le_pow_iff_right (by decide : 1 < 2),List.length_append] at h
  exact h
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
