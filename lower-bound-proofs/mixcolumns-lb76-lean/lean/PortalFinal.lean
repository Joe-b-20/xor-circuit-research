import PortalReject
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Either a stage operand contributing to an arrival belongs to stripe
seven, or the one-branch boundary is forced into a mixed crossing. -/
def UsesSeven (F : List Gate) := ∃ x, Foreign F x ∧ localTo 7 x

def ForcedCross (F : List Gate) (s : Nat) (X : Mask) :=
  ∃ a d : Spot, (arrivals F s = [a,d] ∨ arrivals F s = [d,a]) ∧
    signal F a ∉ stage F ∧ Basic F a ∧ signal F a = val a.2 ∧
    seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1 ∧
    signal F d ∈ stage F ∧ ¬Basic F d ∧ ¬localTo 7 (signal F d) ∧
    ¬Portals.plane X (signal F d) (val a.2) ∧
    ¬Portals.plane X (signal F d) a.2.1 ∧ ¬Portals.plane X (signal F d) a.2.2 ∧
    ∃ u ∈ positions, ∃ v ∈ positions, u ≠ v ∧ u ≠ 7 ∧ v ≠ 7 ∧
      localTo u a.2.1 ∧ localTo v a.2.2 ∧ Traffic F s u v X (signal F d)

theorem mixedForeign (p : Valid F) (ma : a ∈ arrivals F s)
    (mix : signal F a ∉ stage F) (ba : Basic F a) (eq : signal F a = val a.2) :
    Foreign F a.2.1 ∧ Foreign F a.2.2 := by
  have ny : a.2.1 ≠ 0 := by
    intro z;apply mix;rw [eq,val,z,show (0:Mask) ^^^ a.2.2 = a.2.2 by bv_decide];exact ba.2
  have nz : a.2.2 ≠ 0 := by
    intro z;apply mix;rw [eq,val,z,show a.2.1 ^^^ (0:Mask) = a.2.1 by bv_decide];exact ba.1
  have h := (List.mem_filter.mp (arrival.mp ma).2.1).1
  have n : signal F a ≠ 0 := (arrival.mp ma).2.2.2
  have both : rawIn F a.1 a.2.1 = a.2.1 ∧ rawIn F a.1 a.2.2 = a.2.2 := by
    unfold Portals.signal Flow.incoming at n eq;unfold val at eq
    rcases rawCases p h a.2.1 with e|⟨_,e⟩ <;> rcases rawCases p h a.2.2 with f|⟨_,f⟩ <;> bv_decide
  exact ⟨⟨ny,s,a,ma,.inl both.1⟩,⟨nz,s,a,ma,.inr both.2⟩⟩

theorem forceCross (p : Valid F) (small : F.length ≤ 76) (bx : Fold.Band F r t X)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (ordinary : ¬ UsesSeven F) : t ≠ 7 ∧ ForcedCross F s X := by
  obtain ⟨k,km⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [bx.count];decide)
  have ex := bx.imports k km
  have fx : Foreign F X := ex ▸ RankEdit.Pair.stageForeign p km (ex.symm ▸ bx.st)
  have tn : t ≠ 7 := fun e => ordinary ⟨_,fx,e ▸ bx.lane⟩
  refine ⟨tn,?_⟩
  rcases residue p small bx tn cov m cap nl with ⟨k,m,h,l⟩|
      ⟨a,d,pair,mix,ba,eq,h,k,st,nb,no,out,u,us,v,vs,uv,ly,lz,tail⟩
  · exact (ordinary ⟨_,RankEdit.Pair.stageForeign p m h,l⟩).elim
  have ma : a ∈ arrivals F s := by rcases pair with e|e <;> simp [e]
  obtain ⟨fy,fz⟩ := mixedForeign p ma mix ba eq
  have un : u ≠ 7 := fun e => ordinary ⟨_,fy,e ▸ ly⟩
  have vn : v ≠ 7 := fun e => ordinary ⟨_,fz,e ▸ lz⟩
  have bad : Charge F 11 → False := by
    rintro ⟨Q,w,l⟩;have := Bundle.cost88 w;omega
  have left : ¬Portals.plane X (signal F d) a.2.1 :=
    fun pl => bad (eraseInSpan p bx tn cov pair mix eq st nb no out rfl pl ba.2 vs vn lz)
  have right : ¬Portals.plane X (signal F d) a.2.2 :=
    fun pl => bad (eraseInSpan p bx tn cov pair mix eq st nb no out
      (by unfold val;bv_decide) pl ba.1 us un ly)
  exact ⟨a,d,pair,mix,ba,eq,h,k,st,nb,no,out,left,right,u,us,v,vs,uv,un,vn,ly,lz,
    (tail.resolve_left left).resolve_left right⟩

/-- At cost 94 and size 76 with one branching block, the all-ordinary
case requires two entries of different kinds, and at least three distinct
projected requests on the unique overlap stripe. -/
theorem one94 (p : Valid F) (small : F.length ≤ 76) (c : routedCost F = 94)
    (one : (branchBlocks F).length = 1) :
    UsesSeven F ∨ ∃ r ∈ affected F, ∃ s ∈ branchBlocks F, r ≠ s ∧
      ExactSaving F r 2 ∧ ExactSaving F s 4 ∧
      ∃ t X, Fold.Band F r t X ∧ t ≠ 7 ∧ ForcedCross F s X := by
  by_cases ord : UsesSeven F
  · exact .inl ord
  right
  have two := ((Drop.boundary76 history94 p small).resolve_left (by omega)).2.1
  obtain ⟨r,s,m,k,ne,terms⟩ := lone94 p (by omega) c two one
  obtain ⟨_,a,b,nl⟩ := terms.resolve_right (fun h => by have := h.1;omega)
  have sm := (List.mem_filter.mp k).1
  have cover : ∀ j ∈ affected F, j = r ∨ j = s := by
    match h : affected F with
    | [] | [_] | _::_::_::_ => simp [h] at two
    | [i,j] =>
      simp [h] at m sm
      rcases m with rfl|rfl <;> rcases sm with rfl|rfl <;> first | contradiction | simp [or_comm]
  have plain : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
    intro u
    have rm : r ∈ branchBlocks F := List.mem_filter.mpr ⟨m,decide_eq_true u⟩
    match h : branchBlocks F with
    | [] | _::_::_ => simp [h] at one
    | [i] => simp [h] at rm k;exact ne (rm.trans k.symm)
  obtain ⟨_,d,X,mx,nx,imp⟩ := Fold.straightOf p r plain
  obtain ⟨t,st,loc⟩ := laneStage p mx nx
  have bx : Fold.Band F r t X := ⟨st,loc,mx,nx,d,imp⟩
  exact ⟨r,m,s,k,ne,a,b,t,X,bx,forceCross p small bx
    (fun _ _ h => cover _ (historical.affectedOf p h)) sm b.2 nl ord⟩
end
end MC.Cut.Strip.Fold.Triad.PortalFour
