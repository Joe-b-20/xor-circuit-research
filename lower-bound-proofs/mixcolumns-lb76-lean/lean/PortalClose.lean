import PortalThree
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
theorem CoveredBy.turn (c : CoveredBy F X Y Z) : CoveredBy F X Z Y := by
  intro j a m
  have h := c j a m
  unfold Portals.plane at *;bv_decide

theorem repeated (p : Valid F) (bx : Fold.Band F r t X) (z : Z ∈ stage F) (nz : Z ≠ 0)
    (vs : v ∈ positions) (tv : t ≠ v) (tn : t ≠ 7) (vn : v ≠ 7)
    (lz : localTo v Z) (c : CoveredBy F X X Z) : Charge F 11 := by
  have roster : Drop.Roster F [(t,X),(v,Z)] := by
    refine ⟨by simp [tv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl
    · exact ⟨bx.pos,tn,bx.lane,bx.st,bx.ne⟩
    exact ⟨vs,vn,lz,z,nz⟩
  obtain ⟨ρ,q,zero⟩ := roster.batch p
  obtain ⟨P,b,im,fix,cost⟩ := q.ready p
  have x := zero (t,X) (by simp)
  have z1 := zero (v,Z) (by simp)
  exact closed p q.lin b im fix (c.zero q.lin x x z1) (by simp only [List.length_cons,List.length_nil];omega)

theorem separatePlane (p : Valid F) (bx : Fold.Band F r t X)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s)
    (y : signal F a ∈ stage F) (z : signal F d ∈ stage F)
    (us : u ∈ positions) (vs : v ∈ positions) (uv : u ≠ v)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (ly : localTo u (signal F a)) (lz : localTo v (signal F d))
    (c : CoveredBy F X (signal F a) (signal F d)) : Charge F 11 := by
  by_cases tu : t = u
  · subst u
    by_cases eq : X = signal F a
    · rw [←eq] at c
      exact repeated p bx z (arrival.mp md).2.2.2 vs uv tn vn lz c
    exact twoLanes p bx ma y z (arrival.mp md).2.2.2 vs uv tn vn ly lz eq c
  by_cases tv : t = v
  · subst v
    have cc := c.turn
    by_cases eq : X = signal F d
    · rw [←eq] at cc
      exact repeated p bx y (arrival.mp ma).2.2.2 us tu tn un ly cc
    exact twoLanes p bx md z y (arrival.mp ma).2.2.2 us tu tn un lz ly eq cc
  exact threeDistinct p bx ma md y z us vs tu tv uv tn un vn ly lz c

/-- A nonstage import has two stage operands and cannot itself be local. -/
theorem localStage (p : Valid F) (ma : a ∈ arrivals F s)
    (su : u ∈ positions) (l : localTo u (signal F a)) : signal F a ∈ stage F := by
  apply Classical.byContradiction;intro n
  obtain ⟨e,m,k,_⟩ := importedValue p ma n
  rw [e] at l
  exact nonstage (arrival.mp ma).2.1 (keepAll (arrival.mp ma).1 m k (laneOf su l) p.ok.1 p.fr)

def NoSeven (F : List Gate) (s : Nat) :=
  ∀ a ∈ arrivals F s, signal F a ∈ stage F → ¬localTo 7 (signal F a)

theorem planeOrdinary (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (ord : NoSeven F s)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s)
    (y : signal F a ∈ stage F) (z : signal F d ∈ stage F)
    (pl : ∀ k ∈ arrivals F s, Portals.plane (signal F a) (signal F d) (signal F k)) :
    77 ≤ F.length := by
  obtain ⟨u,us,ly⟩ := laneStage p y (arrival.mp ma).2.2.2
  obtain ⟨v,vs,lz⟩ := laneStage p z (arrival.mp md).2.2.2
  have un : u ≠ 7 := fun e => ord a ma y (e ▸ ly)
  have vn : v ≠ 7 := fun e => ord d md z (e ▸ lz)
  by_cases uv : u = v
  · subst v
    have lane : Ripple.InStripe F s u := by
      intro k h
      have b := pl k h
      unfold Portals.plane at b;unfold localTo at ly lz ⊢;bv_decide
    exact commonOrdinary p bx tn us un cov m cap nl lane
      (fun _ h => localStage p h us (lane _ h))
  have c : CoveredBy F X (signal F a) (signal F d) := by
    intro j k h
    rcases cov _ _ h with e|e
    · exact .inl (bx.imports _ (e ▸ h))
    exact .inr (pl _ (e ▸ h))
  obtain ⟨P,w,l⟩ := separatePlane p bx ma md y z us vs uv tn un vn ly lz c
  have := Bundle.cost88 w;omega

/-- No straight block on an ordinary stripe with an all-stage, all-ordinary
four-credit partner can occur at length 76, regardless of how many stripes
are used at the branch. -/
theorem pureOrdinary (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (ord : NoSeven F s) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F) : 77 ≤ F.length := by
  rcases pureClass p m cap nl st with ⟨a,h,d,k,_,c⟩|⟨a,d,o,e,eq,z1,z2,z3,z4⟩
  · exact planeOrdinary p bx tn cov m cap nl ord h k (st _ h) (st _ k) c
  have sum : signal F a ^^^ signal F d ^^^ signal F o ^^^ signal F e = 0 := by bv_decide
  rcases Ripple.dichotomy p eq st sum with ⟨u,su,lane⟩|pair
  · have h : a ∈ arrivals F s := by simp [eq]
    have un : u ≠ 7 := fun e => ord a h (st _ h) (e ▸ lane _ h)
    exact commonOrdinary p bx tn su un cov m cap nl lane st
  rcases pair with ⟨j,_⟩|⟨j,_⟩|⟨_,j⟩ <;> contradiction
end
end MC.Cut.Strip.Fold.Triad.PortalFour
