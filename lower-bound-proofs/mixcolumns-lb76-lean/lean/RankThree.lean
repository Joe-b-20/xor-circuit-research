import RankFrontier
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

open Fold.Bridge
variable {r s : Nat} {a : Spot} {Z : Mask}

/-- Three independent generators, with a fourth nonzero operand allowed
only on the line completed by Y and Z. -/
def three (F : List Gate) (X Y Z : Mask) :=
  Foreign F X ∧ Foreign F Y ∧ Foreign F Z ∧ X ≠ Y ∧ ¬Portals.plane X Y Z

theorem escapePlane (ind : Independent3 F) (A B : Mask) :
    ¬∀ x, Foreign F x → Portals.plane A B x := by
  intro f
  obtain ⟨x,y,z,a,b,c,n,h⟩ := ind
  have u := f _ a;have v := f _ b;have r := f _ c
  have t := a.1;have s := b.1
  apply h;unfold Portals.plane at u v r ⊢;bv_decide

theorem stageArm (p : Valid F) (m : a ∈ arrivals F r) (u : Portals.signal F a ∈ stage F)
    (n : x ≠ 0) (e : rawIn F a.1 a.2.1 = x ∨ rawIn F a.1 a.2.2 = x) :
    x = Portals.signal F a := by
  have y := (arrival.mp m).2.1
  have s := (List.mem_filter.mp y).1
  unfold Portals.signal Flow.incoming at u ⊢
  rcases rawCases p s a.2.1 with l|⟨_,l⟩ <;> rcases rawCases p s a.2.2 with h|⟨_,h⟩
  · bv_decide
  · bv_decide
  · bv_decide
  exact (nonstage y (by simpa only [l,h,val] using u)).elim

theorem stageForeign (p : Valid F) (m : a ∈ arrivals F r)
    (u : Portals.signal F a ∈ stage F) : Foreign F (Portals.signal F a) := by
  have t := arrival.mp m
  have s := (List.mem_filter.mp t.2.1).1
  refine ⟨t.2.2.2,r,a,m,?_⟩
  unfold Portals.signal Flow.incoming at u ⊢
  rcases rawCases p s a.2.1 with l|⟨_,l⟩ <;> rcases rawCases p s a.2.2 with h|⟨_,h⟩
  · bv_decide
  · bv_decide
  · bv_decide
  exact (nonstage t.2.1 (by simpa only [l,h,val] using u)).elim

theorem noUniformPair (p : Valid F) (ind : Independent3 F) (a : X ∈ stage F) (b : Y ∈ stage F)
    (u : ∀ r, ∀ t ∈ arrivals F r, Portals.signal F t = X ∨ Portals.signal F t = Y) : False := by
  apply escapePlane ind X Y
  rintro z ⟨n,r,t,m,e⟩
  rcases u _ _ m with h|h
  · exact .inr (.inl ((stageArm p m (h.symm ▸ a) n e).trans h))
  exact .inr (.inr (.inl ((stageArm p m (h.symm ▸ b) n e).trans h)))

theorem force (ind : Independent3 F)
    (k : ∀ z, Foreign F z → z=X ∨ z=Y ∨ z=Z ∨ z=Y ^^^ Z) :
    X ≠ Y ∧ ¬Portals.plane X Y Z := by
  constructor
  · intro e; apply escapePlane ind Y Z
    intro z m;have h := k _ m;unfold Portals.plane;bv_decide
  intro e; apply escapePlane ind X Y
  intro z m;have h := k _ m;unfold Portals.plane at e ⊢;bv_decide

/-- The double entry is the only exceptional spot. Its charged uses
everywhere else must have zero incoming mask. -/
theorem doubleShape (p : Valid F) (ind : Independent3 F)
    (u : X ∈ stage F) (fx : Foreign F X) (m : a ∈ arrivals F s)
    (cov : ∀ r, ∀ b ∈ arrivals F r, b=a ∨ Portals.signal F b=X) :
    three F X a.2.1 a.2.2 ∧ (∀ z, Foreign F z → z=X ∨ z=a.2.1 ∨ z=a.2.2) ∧
    (∀ j ∈ usesAt F a.2, j ≠ a.1 → rawIn F j a.2.1=0 ∧ rawIn F j a.2.2=0) := by
  have k (z) (f : Foreign F z) : z=X ∨ z=a.2.1 ∨ z=a.2.2 := by
    obtain ⟨n,r,b,t,e⟩ := f
    rcases cov _ _ t with h|h
    · subst b
      have l := (List.mem_filter.mp (arrival.mp m).2.1).1
      rcases rawCases p l a.2.1 with y|⟨_,y⟩ <;> rcases rawCases p l a.2.2 with q|⟨_,q⟩ <;>
        bv_decide
    exact .inl ((stageArm p t (h.symm ▸ u) n e).trans h)
  obtain ⟨d,e⟩ := force (X:=X) (Y:=a.2.1) (Z:=a.2.2) ind
    (fun z n => (k _ n).imp id (fun t => t.imp id Or.inl))
  have y : Foreign F a.2.1 := by
    apply Classical.byContradiction;intro g
    apply escapePlane ind X a.2.2
    intro z n
    rcases k _ n with h|h|h
    · exact .inr (.inl h)
    · exact (g (h ▸ n)).elim
    exact .inr (.inr (.inl h))
  have z : Foreign F a.2.2 := by
    apply Classical.byContradiction;intro g
    apply escapePlane ind X a.2.1
    intro v n
    rcases k _ n with h|h|h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    exact (g (h ▸ n)).elim
  refine ⟨⟨fx,y,z,d,e⟩,k,?_⟩
  intro j l ne
  have j0 : Flow.incoming F j a.2 = 0 := by
    apply Classical.byContradiction;intro h
    have t := cov (block j) (j,a.2) (arrival.mpr ⟨(arrival.mp m).1,l,rfl,h⟩)
    have v : Flow.incoming F j a.2 = X := t.resolve_left (fun g => ne (congrArg Prod.fst g))
    have b := fx.1
    have o := (List.mem_filter.mp l).1
    unfold Portals.plane at e;unfold Flow.incoming at v
    rcases rawCases p o a.2.1 with aa|⟨_,aa⟩ <;> rcases rawCases p o a.2.2 with bb|⟨_,bb⟩ <;>
      bv_decide
  have o := (List.mem_filter.mp l).1
  unfold Portals.plane at e;unfold Flow.incoming at j0
  rcases rawCases p o a.2.1 with aa|⟨_,aa⟩ <;> rcases rawCases p o a.2.2 with bb|⟨_,bb⟩ <;>
    bv_decide

end
end MC.Cut.Strip.RankEdit.Pair
