import PortalResidue
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
def Vanish (F : List Gate) (X Y Z : Mask) :=
  ∀ ρ : Mask → Mask, Lin ρ → ρ X = 0 → ρ Y = 0 → ρ Z = 0 →
    ∀ j, ∀ a ∈ arrivals F j, ρ (signal F a) = 0

def ThreeFree (F : List Gate) (X Y Z : Mask) :=
  ∀ ρ : Mask → Mask, ρ X = 0 → ρ Y = 0 → ρ Z = 0 →
    3 ≤ (F.filter (freeMap F ρ)).length

theorem packTwo (p : Valid F) (ts : t ∈ positions) (vs : v ∈ positions) (tv : t ≠ v)
    (tn : t ≠ 7) (vn : v ≠ 7) (lx : localTo t X) (ly : localTo t Y) (lz : localTo v Z)
    (mx : X ∈ stage F) (my : Y ∈ stage F) (mz : Z ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nz : Z ≠ 0) (ne : X ≠ Y)
    (kill : Vanish F X Y Z) (save : ThreeFree F X Y Z) : Charge F 11 := by
  obtain ⟨ρ,P,ah,x,b,im,d,cost⟩ := injectOne p vs vn lz mz nz
  have fv (v1) (m : v1 ∈ stage F) (l : localTo t v1) : v1 ∈ top P := by
    have e := im v1 m
    rwa [ah.outside _ (other vs ts tv.symm l)] at e
  have syz := (Ripple.oneSpace t).add lx ly
  obtain ⟨R,br,up,yz,fee⟩ := b.extendBase (fv _ mx lx) (fv _ my ly) (laneOf ts syz)
  obtain ⟨σ,Q,w,v1,v2,r,e,h,f,k⟩ := injectPair ts tn lx ly nx ny ne br
    (up.base (fv _ mx lx)) (up.base (fv _ my ly)) yz
  have left (v1) (m : localTo t v1) : plus ρ σ v1 = σ v1 := by
    unfold plus;rw [ah.outside _ (other vs ts tv.symm m)];bv_decide
  have zz : plus ρ σ Z = 0 := by
    unfold plus;rw [x,w.outside _ (other ts vs tv lz)];bv_decide
  have zx := (left _ lx).trans v1
  have zy := (left _ ly).trans v2
  have lin := ah.toLin.merge w.toLin
  have paid := save _ zx zy zz
  refine closed p lin r ?_ (two (ρ:=ρ) (fun v => e (up.base (d v))) f)
    (kill _ lin zx zy zz) (by omega)
  intro v mv
  by_cases j : nib t v = 0
  · unfold plus;rw [w.outside _ j,show ρ v ^^^ v ^^^ v = ρ v by bv_decide]
    exact e (up.base (im _ mv))
  have av := (stageInfo p.fr).2.2.1 _ mv _ ts j
  rw [left _ av];exact h _ av

theorem apartNonbasic (p : Valid F) (md : d ∈ arrivals F s)
    (st : signal F d ∈ stage F) (nb : ¬Basic F d) (mx : X ∈ stage F)
    (ne : X ≠ signal F d) (rd : NextReader F X g) : d.2 ≠ g := by
  intro e;subst g
  apply nb
  rcases rd.2.2.1 with j|j <;> rcases (readerAt p md st).2.2.1 with k|k
  · exact (ne (j.symm.trans k)).elim
  · exact ⟨j.symm ▸ mx,k.symm ▸ st⟩
  · exact ⟨k.symm ▸ st,j.symm ▸ mx⟩
  exact (ne (j.symm.trans k)).elim

theorem mixedSave (p : Valid F) (bx : Fold.Band F r t X)
    (md : d ∈ arrivals F s) (st : signal F d ∈ stage F)
    (nb : ¬Basic F d) (ne : X ≠ signal F d) : ThreeFree F X (signal F d) Z := by
  intro ρ x y z
  obtain ⟨g,h,gh,m,n⟩ := bandReaders p bx
  have a := apartNonbasic p md st nb bx.st ne m
  have b := apartNonbasic p md st nb bx.st ne n
  exact subLen (show [d.2,g,h].Nodup by simp [a,b,gh])
    (show [d.2,g,h] ⊆ F.filter (freeMap F ρ) by
      simp [ReaderCount.member (readerAt p md st) y,ReaderCount.member m x,ReaderCount.member n x])

theorem mixedFour (p : Valid F) (bx : Fold.Band F r t X)
    (ma : a ∈ arrivals F s) (md : d ∈ arrivals F s) (st : signal F d ∈ stage F)
    (nb : ¬Basic F d) (ne : X ≠ signal F d)
    (eq : signal F a = val a.2) (bit : (signal F a).getLsbD b) (hx : X.getLsbD b = false)
    (hd : (signal F d).getLsbD b = false)
    (lin : Lin ρ) (x : ρ X = 0) (y : ρ (signal F d) = 0) (z : ρ (signal F a) = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,h,gh,m,n⟩ := bandReaders p bx
  have ad := apartNonbasic p md st nb bx.st ne m
  have bd := apartNonbasic p md st nb bx.st ne n
  obtain ⟨mem,use,_,_⟩ := arrival.mp ma
  have mark : Mark F b a := ⟨mem,use,((portBit p mem use).mp bit).2.2.1,eq ▸ bit⟩
  have rd := readerAt p md st
  refine fourOf (ReaderCount.member m x) (ReaderCount.member n x) gh
    (ReaderCount.member rd y) (by simp [ad,bd]) (escape p lin mark (eq ▸ z) ?_)
  intro k j
  simp at j;rcases j with rfl|rfl|t
  · exact ⟨X,bx.st,m.2.2.1,x,hx⟩
  · exact ⟨X,bx.st,n.2.2.1,x,hx⟩
  subst k;exact ⟨_,st,rd.2.2.1,y,hd⟩
end
end MC.Cut.Strip.Fold.Triad.PortalFour
