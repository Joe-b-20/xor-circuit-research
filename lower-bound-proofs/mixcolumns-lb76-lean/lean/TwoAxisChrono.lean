import TwoAxisPath
import FreeContact
import TriangleFive
import ShearMix
import MixedCatalog

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Footprint Routes
open Triple (act face)
open MC.Side.OneHeight (low alphabet)
open MC.Side.TwoAxisTable (starts)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat} {a b u v : Nib}

/-- Suppose all mixed wires have one of two low pairs, distinguished by the
    opposite coordinate. The first occurrence of a given nonzero low label
    must be pure. A mixed parent may only change an existing height. -/
theorem twoAxisSix (p : Valid F) (s : Triple.Pair i j)
    (off : ∀ x ∈ wires F, act x = false → odd x = false → nib 7 x = 0)
    (diff : u ≠ v)
    (labels : ∀ x ∈ wires F, nib i x ≠ 0 → nib j x ≠ 0 →
      (nib i x = a ∧ nib j x = u) ∨ (nib i x = b ∧ nib j x = v)) :
    6 ≤ (P F i j).length := by
  apply Nat.le_of_not_gt
  intro small
  have tri : ∀ g ∈ F, nib i (val g) ≠ 0 → nib i g.1 ≠ 0 → nib i g.2 ≠ 0 →
      nib j (val g) = 0 ∧ nib j g.1 = 0 ∧ nib j g.2 = 0 := by
    intro g m x y z
    obtain ⟨h,k⟩ := Flow.parents p m
    have q : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
    have t := labels _ q x
    have l := labels _ h y
    have r := labels _ k z
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    exact MC.Side.TwoAxisTable.triangle diff x y z t l r iv jv
  have rev : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨H,m,perm⟩ := MC.Side.Optimal.optimal (by omega) (triangleReach p rev tri)
  have seen (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0) :
      face i x ∈ alphabet H := by
    have h := pureSet p s u z
    rcases List.mem_append.mp h with r|r
    · rcases List.mem_append.mp r with b|t
      · have tab : ∀ t ∈ MC.Side.base, low t ≠ 0 → t ∈ ([1,2,4,8] : List MC.Side.Val) :=
          by native_decide
        have d : low (face i x) ≠ 0 := by unfold low face;bv_decide
        exact List.mem_append_left _ (List.mem_append_left _ (tab _ b d))
      exact List.mem_append_left _ (List.mem_append_right _ t)
    exact List.mem_append_right _ (perm.mem_iff.mp r)
  obtain ⟨even,_⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp MC.Side.OneHeight.checked H m)
  have par (x : Mask) (u : x ∈ wires F) (v : nib i x ≠ 0) (z : nib j x = 0) :
      odd x = false := by
    have k := List.all_eq_true.mp even _ (seen x u v z)
    unfold face at k
    unfold odd parity
    bv_decide
  have lin (g : Gate) : nib i (val g) = nib i g.1 ^^^ nib i g.2 ∧
      nib j (val g) = nib j g.1 ^^^ nib j g.2 ∧
      face i (val g) = face i g.1 ^^^ face i g.2 ∧ odd (val g) = (odd g.1 ^^ odd g.2) := by
    exact ⟨nibXor _ _ _,nibXor _ _ _,Triple.faceVal i g,by unfold odd parity nib val;bv_decide⟩
  have tab : inputs.all (fun x => decide
      ((odd x = false ∨ nib i x ≠ 0) → face i x ∈ starts)) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  have vanish (x : Mask) (w : x ∈ wires F) (nx : nib i x = 0) (z : nib j x = 0)
      (o : odd x = false) : face i x = 0 := by
    have d : act x = false := by
      simp only [act,stripe,bne_eq_false_iff_eq]
      unfold nib at nx z
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    rw [face,off _ w d o,nx] <;> rfl
  apply MC.Side.TwoAxisTable.path (nib i) (nib j) (face i) odd p.ok.1 m
    (by intro x;unfold low face;bv_decide) lin
    (fun _ w => of_decide_eq_true (List.all_eq_true.mp tab _ w)) vanish
    (fun _ w r z => ⟨seen _ w r z,par _ w r z⟩) diff labels
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0 && !odd x)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t w
  obtain ⟨y,u,rfl⟩ := List.mem_map.mp (need w)
  obtain ⟨v,k⟩ := List.mem_filter.mp u
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp k
  exact ⟨y,p.ok.2 _ v,beq_iff_eq.mp b,by simpa using c,rfl⟩

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
