import PortalSpan
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- If one mixed operand lies in the span of the two pure signals,
only the other operand needs to be erased in addition. -/
theorem eraseInSpan (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (pair : arrivals F s = [a,d] ∨ arrivals F s = [d,a])
    (mix : signal F a ∉ stage F) (eq : signal F a = val a.2)
    (st : signal F d ∈ stage F) (nb : ¬Basic F d)
    (wn : ¬localTo 7 (signal F d)) (out : ¬Portals.plane X (signal F d) (val a.2))
    (sum : val a.2 = Y ^^^ Z) (pl : Portals.plane X (signal F d) Y)
    (mz : Z ∈ stage F) (vs : v ∈ positions) (vn : v ≠ 7) (lz : localTo v Z) :
    Charge F 11 := by
  have ma : a ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have md : d ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have ny : signal F d ≠ 0 := (arrival.mp md).2.2.2
  obtain ⟨u,us,ly⟩ := laneStage p st ny
  have un : u ≠ 7 := fun e => wn (e ▸ ly)
  have sub (j) (k) (m : k ∈ arrivals F j) :
      signal F k = X ∨ signal F k = signal F d ∨ signal F k = Y ^^^ Z := by
    rcases cov _ _ m with e|e
    · exact .inl (bx.imports _ (e ▸ m))
    subst j
    have e : k = a ∨ k = d := by rcases pair with h|h <;> simpa [h,or_comm] using m
    rcases e with rfl|rfl
    · exact .inr (.inr (eq.trans sum))
    exact .inr (.inl rfl)
  have kill : Vanish F X (signal F d) Z := by
    intro ρ lin x y z j k m
    rcases sub _ _ m with h|h|h <;> rw [h]
    · exact x
    · exact y
    have w : ρ Y = 0 := by
      rcases pl with e|e|e|e <;> rw [e]
      · exact lin.zero
      · exact x
      · exact y
      rw [lin.linear,x,y];rfl
    rw [lin.linear,w,z];rfl
  have nz : Z ≠ 0 ∧ X ≠ Z ∧ signal F d ≠ Z := by
    unfold Portals.plane at pl out;bv_decide
  have split : t ≠ u ∨ t ≠ v := by
    apply Classical.byContradiction;intro n
    have tu : t = u := Classical.byContradiction fun k => n (.inl k)
    have tv : t = v := Classical.byContradiction fun k => n (.inr k)
    subst u;subst v
    apply mix;apply localStage p ma bx.pos
    have lx := bx.lane
    unfold Portals.plane at pl;unfold localTo at lx ly lz ⊢;bv_decide
  by_cases e : X = signal F d
  · have tv : t ≠ v := by
      intro tv;subst v
      apply mix;apply localStage p ma bx.pos
      have lx := bx.lane
      unfold Portals.plane at pl;unfold localTo at lx lz ⊢;bv_decide
    apply repeated p bx mz nz.1 vs tv tn vn lz
    intro j k m;have := sub _ _ m
    unfold Portals.plane at pl ⊢;bv_decide
  have save := mixedSave (Z:=Z) p bx md st nb e
  by_cases tu : t = u
  · subst u
    exact packTwo p bx.pos vs (split.resolve_left (by simp)) tn vn bx.lane ly lz
      bx.st st mz bx.ne ny nz.1 e kill save
  by_cases tv : t = v
  · subst v
    exact packTwo p bx.pos us tu tn un bx.lane lz ly bx.st mz st bx.ne nz.1 ny nz.2.1
      (fun _ l x z y => kill _ l x y z) (fun _ x z y => save _ x y z)
  by_cases uv : u = v
  · subst v
    exact packTwo p us bx.pos (Ne.symm tu) un tn ly lz bx.lane st mz bx.st ny nz.1 bx.ne nz.2.2
      (fun _ l y z x => kill _ l x y z) (fun _ y z x => save _ x y z)
  have roster : Drop.Roster F [(t,X),(u,signal F d),(v,Z)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨bx.pos,tn,bx.lane,bx.st,bx.ne⟩
    · exact ⟨us,un,ly,st,ny⟩
    exact ⟨vs,vn,lz,mz,nz.1⟩
  obtain ⟨ρ,q,zero⟩ := roster.batch p
  obtain ⟨P,b,im,fix,cost⟩ := q.ready p
  have x := zero (t,X) (by simp)
  have y := zero (u,signal F d) (by simp)
  have z := zero (v,Z) (by simp)
  obtain ⟨i,hz⟩ := bitOf nz.1
  have hx := apartMask bx.pos vs tv bx.lane lz hz
  have hd := apartMask us vs uv ly lz hz
  have hy : Y.getLsbD i = false := by
    rcases pl with l|l|l|l <;> simp [l,hx,hd]
  have bit : (signal F a).getLsbD i := by simp [eq,sum,hz,hy]
  have all := kill _ q.lin x y z
  have credit := mixedFour p bx ma md st nb e eq bit hx hd q.lin x y (all _ _ ma)
  exact closed p q.lin b im fix all (by simp only [List.length_cons,List.length_nil];omega)
end
end MC.Cut.Strip.Fold.Triad.PortalFour
