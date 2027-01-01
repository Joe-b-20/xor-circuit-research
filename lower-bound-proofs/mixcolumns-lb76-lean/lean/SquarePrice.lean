import SquareSeven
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
theorem pairOutside (p : Routes.Valid F) (bx : Fold.Band F r t X) (byy : Fold.Band F s u Y)
    (tn : t ≠ 7) (un : u ≠ 7) (vs : v ∈ positions)
    (tv : t ≠ v) (uv : u ≠ v) (xy : X ≠ Y) :
    ∃ ρ P n, Lin ρ ∧ ρ X = 0 ∧ ρ Y = 0 ∧ (∀ x, localTo v x → ρ x = x) ∧
      Build [] P ∧ Images F P ρ ∧ Repair P ρ n ∧
      Bundle.totalCost P + n ≤ kept F + (if t = u then 9 else 10) := by
  by_cases tu : t = u
  · subst u
    obtain ⟨P,b,i,c⟩ := start p
    obtain ⟨R,br,up,xy1,fee⟩ := b.extendBase (i bx.st) (i byy.st)
      (laneOf bx.pos ((Ripple.oneSpace t).add bx.lane byy.lane))
    obtain ⟨σ,Q,w,x,z,r,e,h,f,k⟩ := injectPair bx.pos tn bx.lane byy.lane
      bx.ne byy.ne xy br (up.base (i bx.st)) (up.base (i byy.st)) xy1
    refine ⟨σ,Q,_,w.toLin,x,z,fun _ l => w.outside _ (other bx.pos vs tv l),
      r,?_,single f,by simp only [↓reduceIte];omega⟩
    intro x m
    by_cases j : nib t x = 0
    · rw [w.outside _ j];exact e (up.base (i m))
    exact h _ ((stageInfo p.fr).2.2.1 _ m _ bx.pos j)
  obtain ⟨σ,b,z,_⟩ := (Drop.batchNil p).addOne p byy.pos un (by simp)
    byy.lane byy.st byy.ne
  obtain ⟨ρ,d,h,o⟩ := b.addOne p bx.pos tn (by simp [tu]) bx.lane bx.st bx.ne
  obtain ⟨P,c,img,fix,cost⟩ := d.ready p
  exact ⟨ρ,P,_,d.lin,h,(o _ byy.pos (Ne.symm tu) _ byy.lane).trans z,
    d.outside _ vs (by simp [tv.symm,uv.symm]),c,img,fix,by rw [if_neg tu];omega⟩


/-- Killing a same-stripe pair costs nine. If a second pair occurs
anywhere, the available saving drops one more gate. -/
theorem pairPrice (p : Routes.Valid F) (small : F.length ≤ 76)
    (bx : Fold.Band F r t X) (byy : Fold.Band F s u Y)
    (bz : Fold.Band F k v Z) (bw : Fold.Band F i v W)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (tv : t ≠ v) (uv : u ≠ v) (xy : X ≠ Y) (zw : Z ≠ W)
    (all : ∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨ signal F a = Y ∨ signal F a = Z ∨
      signal F a = W) :
    ∃ ρ, Lin ρ ∧ ρ X = 0 ∧ ρ Y = 0 ∧ ρ Z = 0 ∧ ρ W = 0 ∧
      (F.filter (freeMap F ρ)).length ≤ (if t = u then 6 else 7) := by
  obtain ⟨ρ,P,n,lin,x,y,fix,b,img,d,pr⟩ := pairOutside p bx byy tn un bz.pos tv uv xy
  have fv (v1) (m : v1 ∈ stage F) (l : localTo v v1) : v1 ∈ top P := by
    have e := img v1 m
    rwa [fix _ l] at e
  have fz := fv _ bz.st bz.lane
  have fw := fv _ bw.st bw.lane
  obtain ⟨T,bu,up,zw1,fee⟩ := b.extendBase fz fw (laneOf bz.pos ((Ripple.oneSpace v).add bz.lane bw.lane))
  obtain ⟨σ,Q,w,z,j,r,e,h,f,c⟩ := injectPair bz.pos vn bz.lane bw.lane bz.ne bw.ne zw bu
    (up.base fz) (up.base fw) zw1
  have left (v1) (m : localTo v v1) : plus ρ σ v1 = σ v1 := by
    unfold plus;rw [fix _ m];bv_decide
  have zx : plus ρ σ X = 0 := by
    unfold plus;rw [x,w.outside _ (other bz.pos bx.pos (Ne.symm tv) bx.lane)];bv_decide
  have zy : plus ρ σ Y = 0 := by
    unfold plus;rw [y,w.outside _ (other bz.pos byy.pos (Ne.symm uv) byy.lane)];bv_decide
  have zz := (left _ bz.lane).trans z
  have zw := (left _ bw.lane).trans j
  have l := lin.merge w.toLin
  refine ⟨plus ρ σ,l,zx,zy,zz,zw,?_⟩
  apply Nat.le_of_not_gt;intro tooMany
  have rep : Repair Q (plus ρ σ) (bill σ + n) := by
    intro R br sub pay
    obtain ⟨S,bs,inc,out,fee⟩ := restore br pay (σ:=σ) (τ:=ρ) (fun x => sub (f x))
      (fun x => by unfold plus;bv_decide)
    obtain ⟨T,t,total⟩ := d S bs (up.base.trans (e.trans (sub.trans inc))) out
    exact ⟨T,t,by omega⟩
  apply noCheap small
  refine closed p l r ?_ rep ?_ ?_
  · intro v1 m
    by_cases u : nib v v1 = 0
    · unfold plus;rw [w.outside _ u,show ρ v1 ^^^ v1 ^^^ v1 = ρ v1 by bv_decide]
      exact e (up.base (img _ m))
    have av := (stageInfo p.fr).2.2.1 _ m _ bz.pos u
    rw [left _ av];exact h _ av
  · intro i a m;rcases all _ _ m with e|e|e|e <;> rw [e] <;> assumption
  split at pr <;> split at tooMany <;> omega

theorem noTwoPairs (p : Routes.Valid F) (small : F.length ≤ 76)
    (bx : Fold.Band F r t X) (byy : Fold.Band F s t Y)
    (bz : Fold.Band F k v Z) (bw : Fold.Band F i v W)
    (tn : t ≠ 7) (vn : v ≠ 7) (tv : t ≠ v) (xy : X ≠ Y) (zw : Z ≠ W)
    (all : ∀ j, ∀ a ∈ arrivals F j, signal F a = X ∨ signal F a = Y ∨ signal F a = Z ∨
      signal F a = W) : False := by
  obtain ⟨ρ,l,x,y,z,w,cap⟩ := pairPrice p small bx byy bz bw tn tn vn tv tv xy zw all
  have := squareSeven p bx byy bz bw tv xy zw l x y z w
  simp only [↓reduceIte] at cap
  omega

#print axioms noTwoPairs
end
end MC.Cut.Strip.Fold.Triad.Straight
