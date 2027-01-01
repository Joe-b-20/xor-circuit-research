import LightShape
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
theorem fillTriangle (su : u ∈ positions) (a : localTo u X) (b : localTo u Y) (c : localTo u Z)
    (bu : Build [] P) (h : X ∈ top P) (k : Y ∈ top P) (l : Z ∈ top P)
    (d : Y ^^^ Z ∈ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ cube X Y Z ⊆ top Q ∧
       Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  have g := Ripple.oneSpace u
  obtain ⟨R,r,j,xy,n⟩ := bu.extendBase h k (laneOf su (g.add a b))
  obtain ⟨S,q,i,xz,o⟩ := r.extendBase (j.base h) (j.base l) (laneOf su (g.add a c))
  obtain ⟨T,t,v,yz,f⟩ := q.extendBase (i.base (j.base h)) (i.base (j.base d)) (laneOf su (g.add a (g.add b c)))
  have up := (grow (grow j i) v).base
  refine ⟨T,t,up,?_,by omega⟩
  intro x m
  simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self
  · exact up h
  · exact up k
  · exact up l
  · exact v.base (i.base xy)
  · exact v.base xz
  · exact up d
  rw [show X ^^^ Y ^^^ Z = X ^^^ (Y ^^^ Z) by bv_decide];exact yz

theorem triangleCut (su : u ∈ positions) (un : u ≠ 7)
    (a : localTo u X) (b : localTo u Y) (c : localTo u Z)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nz : Z ≠ 0)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) (nw : X ^^^ Y ^^^ Z ≠ 0)
    (bu : Build [] P) (h : X ∈ top P) (k : Y ∈ top P) (l : Z ∈ top P)
    (d : Y ^^^ Z ∈ top P)
    : ∃ σ Q, OnStripe u σ ∧ σ X = 0 ∧ σ Y = 0 ∧ σ Z = 0 ∧
      Build [] Q ∧ top P ⊆ top Q ∧ (∀ x, localTo u x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + 11 := by
  have A := spreadEq su a;have B := spreadEq su b;have C := spreadEq su c
  have S := Ripple.oneSpace u
  have j := nonzero su (S.add (S.add a b) c) nw
  rw [nibXor,nibXor] at j
  obtain ⟨f,v,m,⟨fx,fy,fz⟩,out⟩ := chooseAxis u su _ _ _
    (nonzero su a nx) (nonzero su b ny) (nonzero su c nz)
    (fun e => xy (A.symm.trans ((congrArg (spread u) e).trans B)))
    (fun e => xz (A.symm.trans ((congrArg (spread u) e).trans C)))
    (fun e => yz (B.symm.trans ((congrArg (spread u) e).trans C))) j
  have zero : squash u f v X = 0 ∧ squash u f v Y = 0 ∧ squash u f v Z = 0 := by
    simp only [squash,fx,fy,fz,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  obtain ⟨Q,q,inc,all,cost⟩ := fillTriangle su a b c bu h k l d
  have lin := squashLin su f v
  have pr := cubePrice u su un f v
  refine ⟨squash u f v,Q,⟨lin,?_⟩,zero.1,zero.2.1,zero.2.2,q,inc,?_,?_,by omega⟩
  · intro x z
    have k : x &&& stripe u = 0 := by
      simpa using MC.Cut.extract u su x 0 (z.trans (nib0 _).symm)
    unfold squash;rw [z,noDot];simp only [Bool.false_eq_true,↓reduceIte];unfold erase;bv_decide
  · intro x hx
    have e : erase u x = 0 := by unfold erase;unfold localTo at hx;bv_decide
    rw [squash,e,show ∀ x : Mask, 0 ^^^ x = x from by intro x;bv_decide];split
    · exact inputTop q ((show ∀ i ∈ positions, ∀ v ∈ atoms4, spread i v ∈ (0:Mask)::inputs
        by native_decide) _ su _ m)
    exact List.mem_cons_self
  intro x
  have e := out (nib u x)
  rw [A,B,C,projectPart su] at e
  rw [show squash u f v x ^^^ x = (x &&& stripe u) ^^^ (if dot f (nib u x) then spread u v else 0)
    by unfold squash erase;bv_decide]
  exact all e

theorem saveFiveHere (p : Valid F) (bx : Fold.Band F r t X) (lane : Ripple.InStripe F k t)
    (st : ∀ a ∈ arrivals F k, signal F a ∈ stage F)
    (len : (arrivals F k).length = 3)
    (diff : ∀ a ∈ arrivals F k, X ≠ signal F a)
    (zx : ρ X = 0) (kill : ∀ a ∈ arrivals F k, ρ (signal F a) = 0) :
    5 ≤ (F.filter (freeMap F ρ)).length := by
  let L := (arrivals F k).map Prod.snd
  have nd : L.Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p bx.pos lane h n y)
  have sub : L ⊆ F.filter (freeMap F ρ) := by
    intro g m;obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    exact ReaderCount.member (readerAt p h (st _ h)) (kill _ h)
  have away (g) (m : NextReader F X g) : g ∉ L := by
    intro v;obtain ⟨d,h,rfl⟩ := List.mem_map.mp v
    have y := readerAt p h (st _ h)
    exact separate p bx.pos bx.lane (lane _ h) (diff _ h) bx.st (st _ h) (ReaderCount.member m zx)
      (m.2.2.1.imp Eq.symm Eq.symm) (y.2.2.1.imp Eq.symm Eq.symm)
  obtain ⟨g,h,ne,m,n⟩ := bandReaders p bx
  have nd' : (g::h::L).Nodup := by simp [ne,away _ m,away _ n,nd]
  have save := subLen nd' (List.cons_subset.mpr ⟨ReaderCount.member m zx,
    List.cons_subset.mpr ⟨ReaderCount.member n zx,sub⟩⟩)
  simp only [L,List.length_cons,List.length_map] at save
  omega
namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem triangleAway (tn : t ≠ 7) (un : u ≠ 7)
    (a : Pair F k t t Z W) (sum : Foreign F (Z ^^^ W))
    (ind : Four X Y Z W) (tr : Bridge.Triangle F k) : False := by
  have p := q.ok
  have len : (arrivals F k).length = 3 := by
    obtain ⟨a,d,o,h,_⟩ := tr.2.2.2; simp [h]
  have lane : Ripple.InStripe F k t := by
    intro z mz;have := a.imports _ mz
    have g := a.lz;have f := a.lw
    unfold Portals.plane at this;unfold localTo at g f ⊢;bv_decide
  have diff (z) (m : z ∈ arrivals F k) : X ≠ signal F z := by
    obtain ⟨_,u,v,w⟩ := ind
    have h := a.imports _ m;have := q.bx.ne
    unfold Portals.plane at h u v w;bv_decide
  apply noCheap q.small
  by_cases tu : t = u
  · subst u
    obtain ⟨Q,lin,b,img,d,pr⟩ := stripeBuy p q.bx.pos tn
    have zx : erase t X = 0 := by have := q.bx.lane;unfold localTo at this;unfold erase;bv_decide
    have zy : erase t Y = 0 := by have := q.byy.lane;unfold localTo at this;unfold erase;bv_decide
    have kill (z) (m : z ∈ arrivals F k) : erase t (signal F z) = 0 := by
      have := lane _ m;unfold localTo at this;unfold erase;bv_decide
    have save := saveFiveHere p q.bx lane tr.1 len diff zx kill
    exact closed p lin b img d (q.vanish zx zy kill) (by omega)
  obtain ⟨ρ,P,b,y,h,img,d,c⟩ := injectOne p q.byy.pos un q.byy.lane q.byy.st q.byy.ne
  have fv (v) (m : v ∈ stage F) (l : localTo t v) : v ∈ top P := by
    have e := img v m
    rwa [b.outside _ (other q.byy.pos q.bx.pos (Ne.symm tu) l)] at e
  obtain ⟨_,o,j,z⟩ := ind;have m := sum.1
  unfold Portals.plane at o j z
  obtain ⟨σ,Q,l,x,w1,w2,r,e,h1,f,price⟩ := triangleCut q.bx.pos tn q.bx.lane a.lz a.lw
    q.bx.ne a.fz.1 a.fw.1 (by bv_decide) (by bv_decide) (by bv_decide) (by bv_decide) h
    (fv _ q.bx.st q.bx.lane) (fv _ (RankEdit.Pair.present p a.fz) a.lz)
    (fv _ (RankEdit.Pair.present p a.fw) a.lw)
    (fv _ (RankEdit.Pair.present p sum) ((Ripple.oneSpace t).add a.lz a.lw))
  have left (v) (m : localTo t v) : plus ρ σ v = σ v := by
    unfold plus;rw [b.outside _ (other q.byy.pos q.bx.pos (Ne.symm tu) m)];bv_decide
  have zy : plus ρ σ Y = 0 := by
    unfold plus;rw [y,l.outside _ (other q.bx.pos q.byy.pos tu q.byy.lane)];bv_decide
  have zx := (left _ q.bx.lane).trans x
  have lin := b.toLin.merge l.toLin
  have kill (v) (m : v ∈ arrivals F k) :=
    gone lin ((left _ a.lz).trans w1) ((left _ a.lw).trans w2) (a.imports _ m)
  have save := saveFiveHere p q.bx lane tr.1 len diff zx kill
  refine closed p lin r ?_ (two (ρ:=ρ) (fun v => e (d v)) f)
    (q.vanish zx zy kill) (by omega)
  intro v mv
  by_cases u : nib t v = 0
  · unfold plus;rw [l.outside _ u,show ρ v ^^^ v ^^^ v = ρ v by bv_decide];exact e (img _ mv)
  have av := (stageInfo p.fr).2.2.1 _ mv _ q.bx.pos u
  rw [left _ av];exact h1 _ av
end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
