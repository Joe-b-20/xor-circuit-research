import CommonTuned
import AlignCore

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes MC.Side.Optimal
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {F : List Gate} {i j : Nat} {f : Nib → Nib} {H : List MC.Side.Val}

private theorem rotations {x y z : Nib} (t : Tri H x y z) :
    Tri H y z x ∧ Tri H z x y := by
  obtain ⟨a,u,b,v,w,ex,ey,ez,nx,ny,nz⟩ := t
  have e : b ^^^ (a ^^^ b) = a := by bv_decide
  have d : (a ^^^ b) ^^^ a = b := by bv_decide
  exact ⟨⟨b,v,_,w,e.symm ▸ u,ey,ez,by rw [e,ex],ny,nz,nx⟩,
    ⟨_,w,a,u,d.symm ▸ v,ez,ex,by rw [d,ey],nz,nx,ny⟩⟩

/-- A nonzero additive mark occurs on two of the three wires of a
triangle. The two corresponding transfers would have adjacent labels,
contrary to the separation hypothesis. -/
theorem markedPair (p : Valid F) (_s : Triple.Pair i j)
    (l : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (h : ClosedOn F i j f H) (c : Nib → Bool)
    (add : ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      c (nib i (val g)) = (c (nib i g.1) ^^ c (nib i g.2)))
    (cover : ∀ x ∈ wires F, nib j x ≠ 0 → c (nib i x) →
      ∃ a ∈ transfers F j, label j a = nib j x ∧ c (signal i j a))
    (apart : ∀ a ∈ transfers F j, ∀ b ∈ transfers F j,
      c (signal i j a) → c (signal i j b) → ∀ z, ¬ Tri H (label j a) (label j b) z) :
    ∀ g ∈ F, nib j (val g) ≠ 0 → nib j g.1 ≠ 0 → nib j g.2 ≠ 0 →
      c (nib i (val g)) = false ∧ c (nib i g.1) = false ∧ c (nib i g.2) = false := by
  have no {x y : Mask} {z : Nib} (mx : x ∈ wires F) (my : y ∈ wires F)
      (a : nib j x ≠ 0) (b : nib j y ≠ 0) (t : Tri H (nib j x) (nib j y) z) :
      ¬(c (nib i x) ∧ c (nib i y)) := by
    rintro ⟨cx,cy⟩
    obtain ⟨u,mu,ex,hx⟩ := cover x mx a cx
    obtain ⟨v,mv,ey,hy⟩ := cover y my b cy
    exact apart u mu v mv hx hy z (by rw [ex,ey];exact t)
  intro g m z a b
  have eq := add g m z a b
  have t := tunedTri p l h g m z a b
  obtain ⟨u,v⟩ := Flow.parents p m
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  have ab := no u v a b t
  have bz := no v w b z (rotations t).1
  have za := no w u z a (rotations t).2
  revert eq ab bz za
  cases c (nib i (val g)) <;> cases c (nib i g.1) <;> cases c (nib i g.2) <;> decide

end MC.Cut.Strip.Fold.Triad.TwoGap
