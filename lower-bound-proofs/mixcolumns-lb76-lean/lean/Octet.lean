import SeparationResult

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd move Conflict)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}

private theorem eachBit (h : u ∈ ([1,2,4,8] : List Nib)) :
    TwoGap.Shear.parity u ∧ (∀ a b : Nib, (a ^^^ b) &&& u ≠ 0 →
        a &&& u ≠ 0 ∧ b &&& u = 0 ∨ b &&& u ≠ 0 ∧ a &&& u = 0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> constructor <;> first | decide | (intros; bv_decide)

/-- A gate that attaches the high singleton u to an active wire. -/
def Entry (g : Gate) (u : Nib) : Prop :=
  ((¬act g.1 ∧ nib 7 g.1 = u) ∧ act g.2) ∨ ((¬act g.2 ∧ nib 7 g.2 = u) ∧ act g.1)

private theorem singleStep (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (pu : TwoGap.Shear.parity u) (_mx : x ∈ wires F) (my : y ∈ wires F)
    (mz : z ∈ wires F) (ez : z = x ^^^ y) (hx : ¬act x ∧ nib 7 x = u)
    (hy : nib 7 y &&& u = 0) (hn : ¬act y) :
    ¬act z ∧ nib 7 z = u := by
  have az : ¬act z := by
    have ax := hx.1
    unfold act at ax hn ⊢
    bv_decide
  have nz : nib 7 z = u ^^^ nib 7 y := by rw [ez,nibXor,hx.2]
  by_cases h : nib 7 y = 0
  · exact ⟨az,by rw [nz,h];bv_decide⟩
  have oy : odd y := by
    cases q : odd y
    · have := anyEven33 ok my hn h q;omega
    rfl
  have hnz : nib 7 z ≠ 0 := by
    unfold TwoGap.Shear.parity at pu
    bv_decide
  have ev : odd z = false := by
    unfold odd at oy ⊢
    unfold TwoGap.Shear.parity at pu oy ⊢
    bv_decide
  have := anyEven33 ok mz az hnz ev
  omega

/-- At the projected floor, each of the four high input bits enters an
    active wire directly, possibly after gates invisible in the projection. -/
theorem singleEntries (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (hu : u ∈ ([1,2,4,8] : List Nib)) : ∃ g ∈ F, Entry g u := by
  apply Classical.byContradiction;intro no
  obtain ⟨pu,cross⟩ := eachBit hu
  have prop (x : Mask) (m : x ∈ wires F) :
      nib 7 x &&& u ≠ 0 → ¬act x ∧ nib 7 x = u := by
    apply ancestors (P:= fun z => nib 7 z &&& u ≠ 0 → ¬act z ∧ nib 7 z = u) ok.1 _ _ m
    · intro y h _
      have t : ([1,2,4,8] : List Nib).all (fun b => inputs.all (fun v =>
          decide (nib 7 v &&& b ≠ 0 → ¬act v ∧ nib 7 v = b))) := by native_decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t _ hu) _ h)
    intro g mg a b c
    have l := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
    have r := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
    have v := allWires ok.1 mg (by simp [eqn] : val g ∈ eqn g)
    rw [show nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 from nibXor _ _ _] at c
    rcases cross _ _ c with ⟨h,k⟩|⟨h,k⟩
    · exact singleStep ok cap pu l r v rfl (a h) k (fun t => no ⟨g,mg,.inl ⟨a h,t⟩⟩)
    · exact singleStep ok cap pu r l v (BitVec.xor_comm ..) (b h) k (fun t => no ⟨g,mg,.inr ⟨b h,t⟩⟩)
  have tab : ([1,2,4,8] : List Nib).all (fun b =>
      outputs.any (fun y => decide (nib 7 y &&& b ≠ 0 ∧ nib 7 y ≠ b))) := by native_decide
  obtain ⟨y,m,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab _ hu)
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact b (prop _ (ok.2 _ m) a).2

private theorem entryConflict (mx : x ∈ wires F) (mz : z ∈ wires F)
    (ex : act x) (ey : ¬act y ∧ nib 7 y = u) (ez : z = y ^^^ x)
    (pu : TwoGap.Shear.parity u) : Conflict F x z ∧ nib 7 x ^^^ nib 7 z = u := by
  have n : nib 7 x ^^^ nib 7 z = u := by
    rw [ez,nibXor,ey.2];bv_decide
  have h := ey.1
  unfold act stripe at h
  refine ⟨⟨mx,mz,ex,?_,?_,?_,by rw [n];exact pu⟩,n⟩
  · unfold act stripe at ex ⊢;bv_decide
  all_goals unfold nib; bv_decide

theorem singleConflicts (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (hu : u ∈ ([1,2,4,8] : List Nib)) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u := by
  obtain ⟨g,mg,h⟩ := singleEntries ok cap hu
  have l := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
  have r := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
  have v := allWires ok.1 mg (by simp [eqn] : val g ∈ eqn g)
  rcases h with ⟨q,t⟩|⟨q,t⟩
  · exact ⟨_,_,entryConflict r v t q rfl (eachBit hu).1⟩
  · exact ⟨_,_,entryConflict l v t q (BitVec.xor_comm ..) (eachBit hu).1⟩

/-- All eight odd differences are forced in the original circuit. -/
theorem oddConflicts (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F)
    (pu : TwoGap.Shear.parity u) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u := by
  have c : u ∈ ([1,2,4,8] : List Nib) ∨ u ∈ ([14,13,11,7] : List Nib) := by
    have d : ∀ v : Nib, TwoGap.Shear.parity v →
        v ∈ ([1,2,4,8] : List Nib) ∨ v ∈ ([14,13,11,7] : List Nib) := by native_decide
    exact d _ pu
  rcases c with a|a
  · exact singleConflicts ok cap a
  obtain ⟨g,mg,_,off,l,r,n⟩ := highReleases ok cap _ a
  have k : nib 7 g.1 ^^^ nib 7 g.2 = u := (nibXor ..).symm.trans n
  have mx := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
  have my := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
  refine ⟨_,_,⟨mx,my,l,r,?_,?_,k.symm ▸ pu⟩,k⟩
  all_goals unfold act val stripe at off; unfold nib; bv_decide

end
end MC.Cut.Strip.Fold.Triad.Exterior
