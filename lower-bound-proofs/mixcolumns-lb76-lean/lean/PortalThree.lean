import PortalShared
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Four erased gates persist even if both straight readers are
shared with the other two imports. -/
theorem savedAcross (p : Valid F) (bx : Fold.Band F r t X)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s)
    (y : signal F a ∈ stage F) (z : signal F d ∈ stage F)
    (us : u ∈ positions) (vs : v ∈ positions) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (ly : localTo u (signal F a)) (lz : localTo v (signal F d))
    (lin : Lin ρ) (x : ρ X = 0) (v1 : ρ (signal F a) = 0) (w : ρ (signal F d) = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,h,ne,m,n⟩ := bandReaders p bx
  obtain ⟨b,hb⟩ := bitOf (arrival.mp ma).2.2.2
  obtain ⟨i,hi⟩ := bitOf (arrival.mp md).2.2.2
  have hx := apartMask bx.pos us tu bx.lane ly hb
  have hz := apartMask vs us uv.symm lz ly hb
  have hy := apartMask us vs uv ly lz hi
  have hk := apartMask bx.pos vs tv bx.lane lz hi
  by_cases z0 : d.2 ∈ [g,h]
  · by_cases y0 : a.2 ∈ [g,h]
    · have each (k) (q : k ∈ [g,h]) : NextReader F X k := by
        simp at q;rcases q with rfl|rfl <;> assumption
      exact dualOverlap p lin ma md y z bx.st (each _ y0) (each _ z0) hb hx hz hi hk x v1 w
    exact singleOverlap p lin m n ne bx.st y (readerAt p ma y) y0 md z hi hk hy x w v1
  exact singleOverlap p lin m n ne bx.st z (readerAt p md z) z0 ma y hb hx hz x v1 w

def CoveredBy (F : List Gate) (X Y Z : Mask) :=
  ∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨ Portals.plane Y Z (signal F a)

theorem CoveredBy.zero (c : CoveredBy F X Y Z) (l : Lin ρ)
    (x : ρ X = 0) (y : ρ Y = 0) (z : ρ Z = 0) :
    ∀ j, ∀ a ∈ arrivals F j, ρ (signal F a) = 0 := by
  intro j a m
  rcases c _ _ m with e|e|e|e|e <;> rw [e]
  · exact x
  · exact l.zero
  · exact y
  · exact z
  rw [l.linear,y,z];rfl

theorem threeDistinct (p : Valid F) (bx : Fold.Band F r t X)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s)
    (y : signal F a ∈ stage F) (z : signal F d ∈ stage F)
    (us : u ∈ positions) (vs : v ∈ positions) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (ly : localTo u (signal F a)) (lz : localTo v (signal F d))
    (c : CoveredBy F X (signal F a) (signal F d)) : Charge F 11 := by
  have roster : Drop.Roster F [(t,X),(u,signal F a),(v,signal F d)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨bx.pos,tn,bx.lane,bx.st,bx.ne⟩
    · exact ⟨us,un,ly,y,(arrival.mp ma).2.2.2⟩
    exact ⟨vs,vn,lz,z,(arrival.mp md).2.2.2⟩
  obtain ⟨ρ,q,zero⟩ := roster.batch p
  obtain ⟨P,b,im,fix,cost⟩ := q.ready p
  have x := zero (t,X) (by simp)
  have y1 := zero (u,signal F a) (by simp)
  have z1 := zero (v,signal F d) (by simp)
  have save := savedAcross p bx ma md y z us vs tu tv uv ly lz q.lin x y1 z1
  exact closed p q.lin b im fix (c.zero q.lin x y1 z1) (by simp only [List.length_cons,List.length_nil];omega)

theorem twoLanes (p : Valid F) (bx : Fold.Band F r t X)
    (ma : a ∈ arrivals F s) (y : signal F a ∈ stage F) (z : Z ∈ stage F) (nz : Z ≠ 0)
    (vs : v ∈ positions) (tv : t ≠ v) (tn : t ≠ 7) (vn : v ≠ 7)
    (ly : localTo t (signal F a)) (lz : localTo v Z) (ne : X ≠ signal F a)
    (c : CoveredBy F X (signal F a) Z) : Charge F 11 := by
  obtain ⟨ρ,P,ah,x,b,im,d,cost⟩ := injectOne p vs vn lz z nz
  have fv (v1) (m : v1 ∈ stage F) (l : localTo t v1) : v1 ∈ top P := by
    have e := im v1 m
    rwa [ah.outside _ (other vs bx.pos tv.symm l)] at e
  have syz := (Ripple.oneSpace t).add bx.lane ly
  obtain ⟨R,br,up,yz,fee⟩ := b.extendBase (fv _ bx.st bx.lane) (fv _ y ly) (laneOf bx.pos syz)
  obtain ⟨σ,Q,w,v1,v2,r,e,h,f,k⟩ := injectPair bx.pos tn bx.lane ly bx.ne (arrival.mp ma).2.2.2 ne br
    (up.base (fv _ bx.st bx.lane)) (up.base (fv _ y ly)) yz
  have left (v1) (m : localTo t v1) : plus ρ σ v1 = σ v1 := by
    unfold plus;rw [ah.outside _ (other vs bx.pos tv.symm m)];bv_decide
  have zz : plus ρ σ Z = 0 := by
    unfold plus;rw [x,w.outside _ (other bx.pos vs tv lz)];bv_decide
  have zx := (left _ bx.lane).trans v1
  have zy := (left _ ly).trans v2
  have lin := ah.toLin.merge w.toLin
  have save : 3 ≤ (F.filter (freeMap F (plus ρ σ))).length := by
    obtain ⟨g,h,ne',m,n⟩ := bandReaders p bx
    have read := readerAt p ma y
    have other (g) (m : NextReader F X g) : a.2 ≠ g := by
      intro eq
      have j : NextReader F X a.2 := eq.symm ▸ m
      exact separate p bx.pos bx.lane ly ne bx.st y (ReaderCount.member j zx)
        (j.2.2.1.imp Eq.symm Eq.symm) (read.2.2.1.imp Eq.symm Eq.symm)
    exact subLen (show [a.2,g,h].Nodup by simp [ne',other g m,other h n])
      (show [a.2,g,h] ⊆ F.filter (freeMap F (plus ρ σ)) by
        simp [ReaderCount.member m zx,ReaderCount.member n zx,ReaderCount.member read zy])
  refine closed p lin r ?_ (two (ρ:=ρ) (fun v => e (up.base (d v))) f)
    (c.zero lin zx zy zz) (by omega)
  intro v mv
  by_cases j : nib t v = 0
  · unfold plus;rw [w.outside _ j,show ρ v ^^^ v ^^^ v = ρ v by bv_decide]
    exact e (up.base (im _ mv))
  have av := (stageInfo p.fr).2.2.1 _ mv _ bx.pos j
  rw [left _ av];exact h _ av
end
end MC.Cut.Strip.Fold.Triad.PortalFour
