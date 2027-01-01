import LightCube
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem pairOutside (tn : t ≠ 7) (un : u ≠ 7) (vs : v ∈ positions)
    (tv : t ≠ v) (uv : u ≠ v) (xy : X ≠ Y) :
    ∃ ρ P n, Lin ρ ∧ ρ X = 0 ∧ ρ Y = 0 ∧ (∀ x, localTo v x → ρ x = x) ∧
      Build [] P ∧ Images F P ρ ∧ Repair P ρ n ∧
      Bundle.totalCost P + n ≤ kept F + (if t = u then 9 else 10) := by
  have p := q.ok
  by_cases tu : t = u
  · subst u
    obtain ⟨P,b,i,c⟩ := start p
    obtain ⟨R,br,up,xy1,fee⟩ := b.extendBase (i q.bx.st) (i q.byy.st)
      (laneOf q.bx.pos ((Ripple.oneSpace t).add q.bx.lane q.byy.lane))
    obtain ⟨σ,Q,w,x,z,r,e,h,f,k⟩ := injectPair q.bx.pos tn q.bx.lane q.byy.lane
      q.bx.ne q.byy.ne xy br (up.base (i q.bx.st)) (up.base (i q.byy.st)) xy1
    refine ⟨σ,Q,_,w.toLin,x,z,fun _ l => w.outside _ (other q.bx.pos vs tv l),
      r,?_,single f,by simp only [↓reduceIte];omega⟩
    intro x m
    by_cases j : nib t x = 0
    · rw [w.outside _ j];exact e (up.base (i m))
    exact h _ ((stageInfo p.fr).2.2.1 _ m _ q.bx.pos j)
  obtain ⟨σ,b,z,_⟩ := (Drop.batchNil p).addOne p q.byy.pos un (by simp)
    q.byy.lane q.byy.st q.byy.ne
  obtain ⟨ρ,d,h,o⟩ := b.addOne p q.bx.pos tn (by simp [tu]) q.bx.lane q.bx.st q.bx.ne
  obtain ⟨P,c,img,fix,cost⟩ := d.ready p
  exact ⟨ρ,P,_,d.lin,h,(o _ q.byy.pos (Ne.symm tu) _ q.byy.lane).trans z,
    d.outside _ vs (by simp [tv.symm,uv.symm]),c,img,fix,by rw [if_neg tu];omega⟩

theorem triangleLimit (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (a : Pair F k v v Z W) (sum : Foreign F (Z ^^^ W))
    (ind : Four X Y Z W) (tr : Bridge.Triangle F k) :
    t ≠ v ∧ u ≠ v ∧ ∃ ρ, Lin ρ ∧ ρ X = 0 ∧ ρ Y = 0 ∧ ρ Z = 0 ∧ ρ W = 0 ∧
      (F.filter (freeMap F ρ)).length ≤ (if t = u then 5 else 6) := by
  have tv : t ≠ v := by intro e;subst v;exact q.triangleAway tn un a sum ind tr
  have uv : u ≠ v := by
    intro e;subst v
    have rev : Four Y X Z W := by
      unfold Four Portals.plane at ind ⊢;bv_decide
    exact q.swap.triangleAway un tn a sum rev tr
  obtain ⟨ρ,P,n,lin,x,y,fix,b,img,d,pr⟩ := q.pairOutside tn un a.vp tv uv ind.1
  have fv (v1) (m : v1 ∈ stage F) (l : localTo v v1) : v1 ∈ top P := by
    have e := img v1 m
    rwa [fix _ l] at e
  have ne : Z ≠ W := by have := sum.1;bv_decide
  obtain ⟨σ,Q,w,z,j,r,e,h,f,c⟩ := injectPair a.vp vn a.lz a.lw a.fz.1 a.fw.1 ne b
    (fv _ (RankEdit.Pair.present q.ok a.fz) a.lz) (fv _ (RankEdit.Pair.present q.ok a.fw) a.lw)
    (fv _ (RankEdit.Pair.present q.ok sum) ((Ripple.oneSpace v).add a.lz a.lw))
  have left (v1) (m : localTo v v1) : plus ρ σ v1 = σ v1 := by
    unfold plus;rw [fix _ m];bv_decide
  have zx : plus ρ σ X = 0 := by
    unfold plus;rw [x,w.outside _ (other a.vp q.bx.pos (Ne.symm tv) q.bx.lane)];bv_decide
  have zy : plus ρ σ Y = 0 := by
    unfold plus;rw [y,w.outside _ (other a.vp q.byy.pos (Ne.symm uv) q.byy.lane)];bv_decide
  have zz := (left _ a.lz).trans z
  have zw := (left _ a.lw).trans j
  have l := lin.merge w.toLin
  refine ⟨tv,uv,plus ρ σ,l,zx,zy,zz,zw,?_⟩
  apply Nat.le_of_not_gt;intro tooMany
  have rep : Repair Q (plus ρ σ) (bill σ + n) := by
    intro R br up pay
    obtain ⟨S,bs,inc,out,fee⟩ := restore br pay (σ:=σ) (τ:=ρ) (fun x => up (f x))
      (fun x => by unfold plus;bv_decide)
    obtain ⟨T,t,total⟩ := d S bs (e.trans (up.trans inc)) out
    exact ⟨T,t,by omega⟩
  apply noCheap q.small
  refine closed q.ok l r ?_ rep (q.vanish zx zy (fun _ m => gone l zz zw (a.imports _ m))) ?_
  · intro v1 m
    by_cases u : nib v v1 = 0
    · unfold plus;rw [w.outside _ u,show ρ v1 ^^^ v1 ^^^ v1 = ρ v1 by bv_decide];exact e (img _ m)
    have av := (stageInfo q.ok.fr).2.2.1 _ m _ a.vp u
    rw [left _ av];exact h _ av
  split at pr <;> split at tooMany <;> omega

end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
