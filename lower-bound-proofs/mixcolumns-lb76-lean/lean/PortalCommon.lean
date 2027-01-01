import PortalErase
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- If X itself occurs at the branch then a branch-only projection kills
every import. The price bound is independent of the length of the list. -/
theorem directCharge {N : Nat} (p : Valid F) (bx : Fold.Band F r t X)
    (su : u ∈ positions) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (hit : ∃ a ∈ arrivals F s, X = signal F a)
    (price : N ≤ 11)
    (cut : ∀ P, Build [] P → (∀ x ∈ stage F, localTo u x → x ∈ top P) →
      ∃ σ Q, OnStripe u σ ∧ (∀ a ∈ arrivals F s, σ (signal F a) = 0) ∧
      Build [] Q ∧ top P ⊆ top Q ∧ (∀ x, localTo u x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + N) : Charge F 11 := by
  obtain ⟨a,m,eq⟩ := hit
  obtain ⟨P,b,i,c⟩ := start p
  obtain ⟨σ,Q,l,y,q,e,h,f,k⟩ := cut P b (fun _ m _ => i m)
  refine closed p l.toLin q ?_ (single f) ?_ (by omega)
  · intro x v
    by_cases z : nib u x = 0
    · rw [l.outside _ z];exact e (i v)
    exact h _ ((stageInfo p.fr).2.2.1 _ v _ su z)
  intro j d v
  rcases cov _ _ v with rfl|rfl
  · rw [bx.imports _ v,eq];exact y _ m
  exact y _ v

theorem twoCommon (p : Valid F) (bx : Fold.Band F r t X) (tn : t ≠ 7)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (lane : Ripple.InStripe F s t) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F)
    (e : arrivals F s = [a,d]) (ind : Independent3 F) : Charge F 11 := by
  have h : a ∈ arrivals F s := by simp [e]
  have k : d ∈ arrivals F s := by simp [e]
  have all (j) (v) (m : v ∈ arrivals F j) : signal F v = X ∨
      signal F v = signal F a ∨ signal F v = signal F d := by
    rcases cov _ _ m with u|u
    · exact .inl (bx.imports _ (u ▸ m))
    subst j;simp [e] at m;rcases m with rfl|rfl <;> simp
  have fx : Foreign F X := by
    obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [bx.count];decide)
    have z := bx.imports _ m
    exact z ▸ RankEdit.Pair.stageForeign p m (z.symm ▸ bx.st)
  have fy := RankEdit.Pair.stageForeign p h (st _ h)
  have fz := RankEdit.Pair.stageForeign p k (st _ k)
  have rank : RankEdit.Pair.three F X (signal F a) (signal F d) := by
    refine ⟨fx,fy,fz,RankEdit.Pair.force ind ?_⟩
    rintro x ⟨ne,j,z,m,u⟩
    have v : signal F z ∈ stage F := by
      rcases cov _ _ m with e|e
      · rw [bx.imports z (e ▸ m)];exact bx.st
      exact st _ (e ▸ m)
    rw [RankEdit.Pair.stageArm p m v ne u]
    rcases all j z m with o|o|o <;> simp [o]
  obtain ⟨Q,v,c⟩ := allOnOne p rank bx.pos tn bx.lane (lane _ h) (lane _ k) all (bandReaders p bx)
  exact ⟨Q,v,by omega⟩

theorem groupedCharge {N : Nat} (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (su : u ∈ positions)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (lane : Ripple.InStripe F s u) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F)
    (ind : Independent3 F) (len : 2 ≤ (arrivals F s).length) (price : N ≤ (arrivals F s).length + 7)
    (bound : N ≤ 11)
    (cut : ∀ P, Build [] P → (∀ x ∈ stage F, localTo u x → x ∈ top P) →
      ∃ σ Q, OnStripe u σ ∧ (∀ a ∈ arrivals F s, σ (signal F a) = 0) ∧
      Build [] Q ∧ top P ⊆ top Q ∧ (∀ x, localTo u x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + N) : Charge F 11 := by
  by_cases ne : t ≠ u
  · exact separateCharge p bx tn su ne cov lane st price cut
  obtain rfl := not_not.mp ne
  by_cases hit : ∃ a ∈ arrivals F s, X = signal F a
  · exact directCharge p bx su cov hit bound cut
  by_cases l : 3 ≤ (arrivals F s).length
  · exact sameStripe p bx tn cov lane st l (fun a m z => hit ⟨a,m,z⟩)
  have eq : (arrivals F s).length = 2 := by omega
  match h : arrivals F s with
  | [a,d] => exact twoCommon p bx tn cov lane st h ind
  | [] | [_] | _::_::_::_ => simp [h] at eq

/-- The exact-4 branch cannot consist solely of stage signals on one
ordinary stripe when the straight block also imports an ordinary stripe. -/
theorem commonOrdinary (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (su : u ∈ positions) (un : u ≠ 7)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (lane : Ripple.InStripe F s u) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F) : 77 ≤ F.length := by
  apply Classical.byContradiction;intro small
  have ind := (historical.rank p (by omega)).resolve_right
    (fun h => by have := RankEdit.Pair.pairCase78 p h; omega)
  have len := (localFour p m cap nl).1
  have nz (z) (m : z ∈ arrivals F s) : signal F z ≠ 0 := (arrival.mp m).2.2.2
  suffices Charge F 11 by
    obtain ⟨P,v,h⟩ := this;have := Bundle.cost88 v;omega
  rcases pureClass p m cap nl st with ⟨a,h,d,k,ne,c⟩|⟨a,d,o,e,eq,z1,z2,z3,z4⟩
  · refine groupedCharge (N:=9) p bx tn su cov lane st ind len (by omega) (by decide) ?_
    intro P b fv
    exact pairCut su un (lane _ h) (lane _ k) (nz _ h) (nz _ k) ne b
      (fv _ (st _ h) (lane _ h)) (fv _ (st _ k) (lane _ k)) c
  refine groupedCharge (N:=11) p bx tn su cov lane st ind len (by simp [eq]) (by decide) ?_
  intro P b fv
  have ma : a ∈ arrivals F s := by simp [eq]
  have md : d ∈ arrivals F s := by simp [eq]
  have mo : o ∈ arrivals F s := by simp [eq]
  have me : e ∈ arrivals F s := by simp [eq]
  have here (v) (h : v ∈ arrivals F s) := fv _ (st _ h) (lane _ h)
  refine cubeCut su un (lane _ ma) (lane _ md) (lane _ mo) (nz _ ma) (nz _ md) (nz _ mo)
    z1 z2 z3 (by rw [z4];exact nz _ me) b (here _ ma) (here _ md) (here _ mo)
    (by rw [z4];exact here _ me) ?_
  intro v mv;simp [eq] at mv
  rcases mv with rfl|rfl|rfl|rfl <;> simp [oneOf,z4]
end
end MC.Cut.Strip.Fold.Triad.PortalFour
