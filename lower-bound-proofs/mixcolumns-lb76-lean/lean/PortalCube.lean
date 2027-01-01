import PortalEscape
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Killing a second stripe while preserving a previously edited table.
One extra addition covers the missing sum of a pair. -/
theorem pairCut (su : u ∈ positions) (un : u ≠ 7) (ly : localTo u Y) (lz : localTo u Z)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (ne : Y ≠ Z)
    (b : Build [] P) (h : Y ∈ top P) (k : Z ∈ top P)
    (cov : ∀ a ∈ arrivals F s, Portals.plane Y Z (signal F a)) :
    ∃ σ Q, OnStripe u σ ∧ (∀ a ∈ arrivals F s, σ (signal F a) = 0) ∧
      Build [] Q ∧ top P ⊆ top Q ∧ (∀ x, localTo u x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + 9 := by
  obtain ⟨R,br,up,yz,fee⟩ := b.extendBase h k (laneOf su ((Ripple.oneSpace u).add ly lz))
  obtain ⟨σ,Q,w,y,z,r,e,m,f,c⟩ := injectPair su un ly lz ny nz ne br (up.base h) (up.base k) yz
  refine ⟨σ,Q,w,?_,r,up.base.trans e,m,f,by omega⟩
  intro a v
  rcases cov a v with t|t|t|t
  · exact ((arrival.mp v).2.2.2 t).elim
  · rw [t,y]
  · rw [t,z]
  rw [t,w.linear,y,z];rfl

theorem fillCube (su : u ∈ positions) (a : localTo u X) (b : localTo u Y) (c : localTo u Z)
    (bu : Build [] P) (h : X ∈ top P) (k : Y ∈ top P) (l : Z ∈ top P)
    (d : X ^^^ Y ^^^ Z ∈ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ cube X Y Z ⊆ top Q ∧
       Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  have g := Ripple.oneSpace u
  obtain ⟨R,r,j,xy,n⟩ := bu.extendBase h k (laneOf su (g.add a b))
  obtain ⟨S,q,i,xz,o⟩ := r.extendBase (j.base h) (j.base l) (laneOf su (g.add a c))
  obtain ⟨T,t,v,yz,f⟩ := q.extendBase (i.base (j.base k)) (i.base (j.base l)) (laneOf su (g.add b c))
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
  · exact yz
  exact up d

/-- Four distinct imports summing to zero can be erased at price at most 11,
even with edits on the other stripes already in place. -/
theorem cubeCut (su : u ∈ positions) (un : u ≠ 7)
    (a : localTo u X) (b : localTo u Y) (c : localTo u Z)
    (nx : X ≠ 0) (ny : Y ≠ 0) (nz : Z ≠ 0)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z) (nw : X ^^^ Y ^^^ Z ≠ 0)
    (bu : Build [] P) (h : X ∈ top P) (k : Y ∈ top P) (l : Z ∈ top P)
    (d : X ^^^ Y ^^^ Z ∈ top P)
    (cov : ∀ a ∈ arrivals F s, oneOf X Y Z (X ^^^ Y ^^^ Z) (signal F a)) :
    ∃ σ Q, OnStripe u σ ∧ (∀ a ∈ arrivals F s, σ (signal F a) = 0) ∧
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
  obtain ⟨Q,q,inc,all,cost⟩ := fillCube su a b c bu h k l d
  have lin := squashLin su f v
  have pr := cubePrice u su un f v
  refine ⟨squash u f v,Q,⟨lin,?_⟩,?_,q,inc,?_,?_,by omega⟩
  · intro x z
    have k : x &&& stripe u = 0 := by
      simpa using MC.Cut.extract u su x 0 (z.trans (nib0 _).symm)
    unfold squash;rw [z,noDot];simp only [Bool.false_eq_true,↓reduceIte];unfold erase;bv_decide
  · intro a m
    rcases cov a m with t|t|t|t <;> rw [t]
    · exact zero.1
    · exact zero.2.1
    · exact zero.2.2
    rw [lin.linear,lin.linear,zero.1,zero.2.1,zero.2.2];rfl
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

/-- A straight two-reader block plus a branch on another ordinary stripe.
The free gates include all branch readers and at least one further gate,
even if both of the straight readers are shared. -/
theorem separateCharge {N : Nat} (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (su : u ∈ positions) (ne : t ≠ u)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (lane : Ripple.InStripe F s u) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F)
    (price : N ≤ (arrivals F s).length + 7)
    (cut : ∀ P, Build [] P → (∀ x ∈ stage F, localTo u x → x ∈ top P) →
      ∃ σ Q, OnStripe u σ ∧ (∀ a ∈ arrivals F s, σ (signal F a) = 0) ∧
      Build [] Q ∧ top P ⊆ top Q ∧ (∀ x, localTo u x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + N) : Charge F 11 := by
  obtain ⟨ρ,P,a,x,b,img,d,c⟩ := injectOne p bx.pos tn bx.lane bx.st bx.ne
  have fv (v) (m : v ∈ stage F) (l : localTo u v) : v ∈ top P := by
    have e := img v m
    rwa [a.outside _ (other bx.pos su ne l)] at e
  obtain ⟨σ,Q,l,y,q,e,h,f,k⟩ := cut P b fv
  have left (v) (m : localTo u v) : plus ρ σ v = σ v := by
    unfold plus;rw [a.outside _ (other bx.pos su ne m)];bv_decide
  have zx : plus ρ σ X = 0 := by
    unfold plus;rw [x,l.outside _ (other su bx.pos ne.symm bx.lane)];bv_decide
  have zy (a) (n : a ∈ arrivals F s) := (left _ (lane a n)).trans (y a n)
  have lin := a.toLin.merge l.toLin
  have save := otherSide p bx su ne lin zx lane st zy
  refine closed p lin q ?_ (two (ρ:=ρ) (fun v => e (d v)) f) ?_ (by omega)
  · intro v mv
    by_cases j : nib u v = 0
    · unfold plus;rw [l.outside _ j,show ρ v ^^^ v ^^^ v = ρ v by bv_decide];exact e (img _ mv)
    have av := (stageInfo p.fr).2.2.1 _ mv _ su j
    rw [left _ av];exact h _ av
  intro j a m
  rcases cov _ _ m with rfl|rfl
  · rw [bx.imports _ m,zx]
  exact zy _ m
end
end MC.Cut.Strip.Fold.Triad.PortalFour
