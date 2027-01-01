import PortalRepeated
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- The entire set of contributing raw stage operands is a basis with
four elements. Over F₂ it is enough to exclude the two individual
residues and their sum from the plane of the first two. -/
def ExactBasis4 (F : List Gate) :=
  ∃ X Y Z W, Foreign F X ∧ Foreign F Y ∧ Foreign F Z ∧ Foreign F W ∧
    X ≠ Y ∧ ¬Portals.plane X Y Z ∧ ¬Portals.plane X Y W ∧ ¬Portals.plane X Y (Z ^^^ W) ∧
    ∀ x, Foreign F x → x = X ∨ x = Y ∨ x = Z ∨ x = W

theorem basis (p : Valid F) (small : F.length ≤ 76) (bx : Fold.Band F r t X) (tn : t ≠ 7)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s) (cross : ForcedCross F s X) :
    ExactBasis4 F := by
  obtain ⟨a,d,pair,mix,ba,eq,h,k,st,nb,no,out,left,right,u,us,v,vs,uv,un,vn,ly,lz,op,_⟩ := cross
  have md : d ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have ma : a ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  obtain ⟨fy,fz⟩ := mixedForeign p ma mix ba eq
  obtain ⟨j,mj⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [bx.count];decide)
  have ex := bx.imports j mj
  have fx : Foreign F X := ex ▸ RankEdit.Pair.stageForeign p mj (ex.symm ▸ bx.st)
  have fd := RankEdit.Pair.stageForeign p md st
  have xd := noRepeat p (by omega) bx tn cov pair eq us vs uv ly lz left right out op
  refine ⟨X,signal F d,a.2.1,a.2.2,fx,fd,fy,fz,xd,left,right,out,?_⟩
  rintro x ⟨ne,i,z,m,e⟩
  rcases cov _ _ m with rfl|rfl
  · have exp := bx.imports _ m
    exact .inl ((RankEdit.Pair.stageArm p m (exp.symm ▸ bx.st) ne e).trans exp)
  have choose : z = a ∨ z = d := by rcases pair with h|h <;> simpa [h,or_comm] using m
  rcases choose with rfl|rfl
  · have t := (List.mem_filter.mp (arrival.mp m).2.1).1
    rcases rawCases p t z.2.1 with h|⟨_,h⟩ <;> rcases rawCases p t z.2.2 with q|⟨_,q⟩ <;> bv_decide
  exact .inr (.inl (RankEdit.Pair.stageArm p m st ne e))

/-- At routed cost 94 with one branch, excluding stripe seven forces
four independent foreign operands and the mixed-pair crossing conditions. -/
theorem basis94 (p : Valid F) (small : F.length ≤ 76) (c : routedCost F = 94)
    (one : (branchBlocks F).length = 1) :
    UsesSeven F ∨ (ExactBasis4 F ∧ ∃ r ∈ affected F, ∃ s ∈ branchBlocks F, r ≠ s ∧
      ExactSaving F r 2 ∧ ExactSaving F s 4 ∧
      ∃ t X, Fold.Band F r t X ∧ t ≠ 7 ∧ ForcedCross F s X) := by
  rcases one94 p small c one with hi|⟨r,m,s,k,ne,a,b,t,X,bx,tn,cross⟩
  · exact .inl hi
  have two := ((Drop.boundary76 history94 p small).resolve_left (by omega)).2.1
  have sm := (List.mem_filter.mp k).1
  have cover : ∀ j ∈ affected F, j = r ∨ j = s := by
    match h : affected F with
    | [] | _::_::_::_ | [_] => simp [h] at two
    | [i,j] =>
      simp [h] at m sm
      rcases m with rfl|rfl <;> rcases sm with rfl|rfl <;> first | contradiction | simp [or_comm]
  have rank := basis p small bx tn (fun _ _ h => cover _ (historical.affectedOf p h)) cross
  exact .inr ⟨rank,r,m,s,k,ne,a,b,t,X,bx,tn,cross⟩
end
end MC.Cut.Strip.Fold.Triad.PortalFour
