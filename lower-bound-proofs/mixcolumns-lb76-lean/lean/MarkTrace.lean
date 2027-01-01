import AlignCore
import NibExchange
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes Triple
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
variable {F L : List Gate} {i j : Nat} {c : Nib → Bool} {y b : Nib} {x : Mask}

/-- At a fixed nonzero j value, trace a binary linear observation back
to an input or a gate with two nonzero j operands. A transfer changes
nothing in this observation when its incoming signal tests false. -/
theorem markTrace (p : Valid F) (s : Triple.Pair i j) (z : c 0 = false)
    (m : x ∈ wires F) (e : nib j x = y) (n : y ≠ 0)
    (no : ∀ g ∈ transfers F j, label j g = y → c (signal i j g) = false)
    (add : ∀ g ∈ transfers F j, label j g = y →
      c (nib i (val g)) = (c (nib i g.1) ^^ c (nib i g.2))) :
    (y ∈ [1,2,4,8] ∧ c (nib i x) = false) ∨
      ∃ g ∈ F, nib j g.1 ≠ 0 ∧ nib j g.2 ≠ 0 ∧ nib j (val g) = y ∧
        c (nib i (val g)) = c (nib i x) := by
  revert e
  apply ancestors (P:=fun w => nib j w = y →
    (y ∈ [1,2,4,8] ∧ c (nib i w) = false) ∨
    ∃ g ∈ F, nib j g.1 ≠ 0 ∧ nib j g.2 ≠ 0 ∧ nib j (val g) = y ∧
      c (nib i (val g)) = c (nib i w)) p.ok.1 _ _ m
  · intro w u _ e
    have tab : inputs.all (fun v => decide (nib j v = 0 ∨
        nib j v ∈ [1,2,4,8] ∧ nib i v = 0)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    obtain ⟨a,d⟩ := (of_decide_eq_true (List.all_eq_true.mp tab w u)).resolve_left
      (fun k => n (e.symm.trans k))
    exact .inl ⟨e ▸ a,by rw [d,z]⟩
  intro g mg l r e
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have clean (v : Mask) (h : Triple.quiet v) : nib i v = 0 ∧ nib j v = 0 := by
    obtain ⟨k,t⟩ := Prod.mk.inj ((quietView s).mp h)
    exact ⟨by unfold face at k;bv_decide,t⟩
  by_cases a : Triple.quiet g.1
  · obtain ⟨u,w⟩ := clean _ a
    rw [show nib i (val g) = nib i g.2 by bv_decide]
    exact r (by bv_decide)
  by_cases d : Triple.quiet g.2
  · obtain ⟨u,w⟩ := clean _ d
    rw [show nib i (val g) = nib i g.1 by bv_decide]
    exact l (by bv_decide)
  have nz : nib j (val g) ≠ 0 := fun k => n (e.symm.trans k)
  have active : Triple.act (val g) := by
    apply bne_iff_ne.mpr
    have sj : j = 3 ∨ j = 0 := s.imp And.right And.right
    rcases sj with rfl|rfl <;> unfold nib at nz <;> unfold stripe <;> bv_decide
  have lv : Triple.live g := by simp [Triple.live,feed,active,a,d]
  by_cases h : nib j g.1 = 0
  · have u := transOf mg lv nz (.inl h)
    have t := no g u e
    rw [signal,parent0,if_pos h] at t
    rw [add g u e,t,Bool.false_xor]
    exact r (by bv_decide)
  by_cases k : nib j g.2 = 0
  · have u := transOf mg lv nz (.inr k)
    have t := no g u e
    rw [signal,parent0,if_neg h] at t
    rw [add g u e,t,Bool.xor_false]
    exact l (by bv_decide)
  exact .inr ⟨g,mg,h,k,e,rfl⟩


/-- On a transfer both operands project into the span. The parent whose
j projection vanishes contributes the signal, and the other is covered
by the ancestry argument for all wires with nonzero j projection. -/
theorem transferNibChiAdd (p : Valid F) (s : Triple.Pair i j)
    (cover : (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)))
    (mb : b ∈ L.map (signal i j)) (g : Gate) (mg : g ∈ transfers F j) :
    nibChi (L.map (signal i j)) b (nib i (val g)) =
      (nibChi (L.map (signal i j)) b (nib i g.1) ^^
       nibChi (L.map (signal i j)) b (nib i g.2)) := by
  obtain ⟨m,h⟩ := List.mem_filter.mp (List.mem_filter.mp mg).1
  have nz := bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).2
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have a : nib i (parent0 j g) ∈ nibSums (L.map (signal i j)) :=
    cover (List.mem_map_of_mem mg)
  obtain ⟨u,v⟩ := Flow.parents p m
  rw [show nib i (val g) = nib i g.1 ^^^ nib i g.2 from nibXor _ _ _]
  by_cases t : nib j g.1 = 0
  · rw [parent0,if_pos t] at a
    exact nibChiAdd mb a (coversAll p s cover v (by bv_decide))
  rw [parent0,if_neg t] at a
  exact nibChiAdd mb (coversAll p s cover u t) a

theorem traceNibChi (p : Valid F) (s : Triple.Pair i j)
    (cover : (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)))
    (mb : b ∈ L.map (signal i j)) (m : x ∈ wires F) (e : nib j x = y) (n : y ≠ 0)
    (no : ∀ g ∈ transfers F j, label j g = y →
      nibChi (L.map (signal i j)) b (signal i j g) = false) :
    (y ∈ [1,2,4,8] ∧ nibChi (L.map (signal i j)) b (nib i x) = false) ∨
      ∃ g ∈ F, nib j g.1 ≠ 0 ∧ nib j g.2 ≠ 0 ∧ nib j (val g) = y ∧
        nibChi (L.map (signal i j)) b (nib i (val g)) =
          nibChi (L.map (signal i j)) b (nib i x) :=
  markTrace p s (nibChiZero _ _) m e n no
    (fun g mg _ => transferNibChiAdd p s cover mb g mg)

end MC.Cut.Strip.Fold.Triad.TwoGap
