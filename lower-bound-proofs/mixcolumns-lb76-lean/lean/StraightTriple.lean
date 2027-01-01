import StraightSites
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

theorem sixReaders (p : Routes.Valid F) (bx : Fold.Band F r t X) (byy : Fold.Band F s t Y)
    (bz : Fold.Band F k t Z) (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (x : ρ X = 0) (y : ρ Y = 0) (z : ρ Z = 0) :
    6 ≤ (F.filter (freeMap F ρ)).length := by
  have apart {i j A B g h} (u : Fold.Band F i t A) (v : Fold.Band F j t B)
      (m : A ≠ B) (a : ρ A = 0) (g1 : NextReader F A g) (h1 : NextReader F B h) : g ≠ h := by
    intro eq;subst h
    exact separate p u.pos u.lane v.lane m u.st v.st (ReaderCount.member g1 a)
      (g1.2.2.1.imp Eq.symm Eq.symm) (h1.2.2.1.imp Eq.symm Eq.symm)
  obtain ⟨a,b,ab,ra,rb⟩ := bandReaders p bx
  obtain ⟨c,d,cd,rc,rd⟩ := bandReaders p byy
  obtain ⟨e,f,ef,re,rf⟩ := bandReaders p bz
  have nd : [a,b,c,d,e,f].Nodup := by
    simp [ab,cd,ef,apart bx byy xy x ra rc,apart bx byy xy x ra rd,apart bx byy xy x rb rc,
      apart bx byy xy x rb rd,apart bx bz xz x ra re,apart bx bz xz x ra rf,
      apart bx bz xz x rb re,apart bx bz xz x rb rf,apart byy bz yz y rc re,
      apart byy bz yz y rc rf,apart byy bz yz y rd re,apart byy bz yz y rd rf]
  exact subLen nd (show [a,b,c,d,e,f] ⊆ F.filter (freeMap F ρ) by
    simp [ReaderCount.member ra x, ReaderCount.member rb x, ReaderCount.member rc y,
      ReaderCount.member rd y, ReaderCount.member re z, ReaderCount.member rf z])

theorem threeOnOne (p : Routes.Valid F) (l : F.length ≤ 76) (bx : Fold.Band F r t X)
    (byy : Fold.Band F s t Y) (bz : Fold.Band F k t Z) (bw : Fold.Band F i u W)
    (tn : t ≠ 7) (un : u ≠ 7) (ind : Four X Y Z W)
    (all : ∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨ signal F a = Y ∨ signal F a = Z ∨
      signal F a = W) : False := by
  have xy := ind.1
  have xz : X ≠ Z := fun e => ind.2.1 (.inr (.inl e.symm))
  have yz : Y ≠ Z := fun e => ind.2.1 (.inr (.inr (.inl e.symm)))
  have nz : X ^^^ Y ^^^ Z ≠ 0 := by have h := ind.2.1;unfold Portals.plane at h;bv_decide
  have vanish (ρ : Mask → Mask) (x : ρ X = 0) (y : ρ Y = 0) (z : ρ Z = 0) (w : ρ W = 0)
      (j) (a) (m : a ∈ arrivals F j) : ρ (signal F a) = 0 := by
    rcases all _ _ m with e|e|e|e <;> rw [e] <;> assumption
  apply noCheap l
  by_cases tu : t = u
  · subst u
    obtain ⟨Q,lin,b,img,d,pr⟩ := stripeBuy p bx.pos tn
    have kill (x) (e : localTo t x) : erase t x = 0 := by unfold erase;unfold localTo at e;bv_decide
    have zx := kill _ bx.lane;have zy := kill _ byy.lane;have zz := kill _ bz.lane
    have save := sixReaders p bx byy bz xy xz yz zx zy zz
    exact closed p lin b img d (vanish _ zx zy zz (kill _ bw.lane)) (by omega)
  obtain ⟨ρ,P,b,w,h,img,d,c⟩ := injectOne p bw.pos un bw.lane bw.st bw.ne
  have fv (v) (m : v ∈ stage F) (l : localTo t v) : v ∈ top P := by
    have e := img v m
    rwa [b.outside _ (other bw.pos bx.pos (Ne.symm tu) l)] at e
  have fy := fv _ byy.st byy.lane
  have fz := fv _ bz.st bz.lane
  obtain ⟨T,bu,inc,yz1,fee⟩ := h.extendBase fy fz (laneOf bx.pos ((Ripple.oneSpace t).add byy.lane bz.lane))
  obtain ⟨σ,Q,r,x,y,z,rq,e,h1,f,price⟩ := triangleCut bx.pos tn bx.lane byy.lane bz.lane
    bx.ne byy.ne bz.ne xy xz yz nz bu (inc.base (fv _ bx.st bx.lane)) (inc.base fy) (inc.base fz) yz1
  have left (v) (m : localTo t v) : plus ρ σ v = σ v := by
    unfold plus;rw [b.outside _ (other bw.pos bx.pos (Ne.symm tu) m)];bv_decide
  have zw : plus ρ σ W = 0 := by
    unfold plus;rw [w,r.outside _ (other bx.pos bw.pos tu bw.lane)];bv_decide
  have zx := (left _ bx.lane).trans x
  have zy := (left _ byy.lane).trans y
  have zz := (left _ bz.lane).trans z
  have lin := b.toLin.merge r.toLin
  have save := sixReaders p bx byy bz xy xz yz zx zy zz
  refine closed p lin rq ?_ (two (ρ:=ρ) (fun v => e (inc.base (d v))) f)
    (vanish _ zx zy zz zw) (by omega)
  intro v mv
  by_cases u : nib t v = 0
  · unfold plus;rw [r.outside _ u,show ρ v ^^^ v ^^^ v = ρ v by bv_decide]
    exact e (inc.base (img _ mv))
  have av := (stageInfo p.fr).2.2.1 _ mv _ bx.pos u
  rw [left _ av];exact h1 _ av

#print axioms threeOnOne
end
end MC.Cut.Strip.Fold.Triad.Straight
