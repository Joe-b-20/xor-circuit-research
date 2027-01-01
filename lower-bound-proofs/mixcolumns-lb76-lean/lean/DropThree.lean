import DropBatch
import TripleSaves
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- Three ordinary stripes, without any restriction on routed cost. -/
theorem distinctThree (floor : Floor88) (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (ts : t ∈ positions) (us : u ∈ positions) (vs : v ∈ positions)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (lx : localTo t X) (ly : localTo u Y) (lz : localTo v Z)
    (cov : ∀ x, Foreign F x → x = X ∨ x = Y ∨ x = Z)
    (rx : TwoReaders F X) (ry : TwoReaders F Y) (rz : TwoReaders F Z) : 78 ≤ F.length := by
  have roster : Roster F [(t,X),(u,Y),(v,Z)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m
    simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨ts,tn,lx,RankEdit.Pair.present p ind.1,ind.1.1⟩
    · exact ⟨us,un,ly,RankEdit.Pair.present p ind.2.1,ind.2.1.1⟩
    exact ⟨vs,vn,lz,RankEdit.Pair.present p ind.2.2.1,ind.2.2.1.1⟩
  obtain ⟨ρ,lin,a,h⟩ := roster.cost floor p (by intro x f;simpa using cov x f)
  have z := saveFive p ind rx ry rz lin (a (t,X) (by simp)) (a (u,Y) (by simp)) (a (v,Z) (by simp))
  change 88 + (F.filter (freeMap F ρ)).length ≤ F.length + 15 at h
  omega

theorem twoStripes (floor : Floor88) (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (ts : t ∈ positions) (us : u ∈ positions) (tn : t ≠ 7) (un : u ≠ 7) (tu : t ≠ u)
    (lx : localTo t X) (ly : localTo u Y) (lz : localTo u Z)
    (cov : ∀ j, ∀ a ∈ arrivals F j, Portals.signal F a = X ∨
        Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (rx : TwoReaders F X) (ry : TwoReaders F Y) (rz : TwoReaders F Z) : 79 ≤ F.length := by
  obtain ⟨fx,fy,fz,xy,n⟩ := ind
  have diff : Y ≠ Z := fun e => n (.inr (.inr (.inl e.symm)))
  obtain ⟨ρ,P,a,x,b,im,d,c⟩ := injectOne p ts tn lx (RankEdit.Pair.present p fx) fx.1
  have fv (v) (m : Foreign F v) (l : localTo u v) : v ∈ top P := by
    have e := im v (RankEdit.Pair.present p m)
    rwa [a.outside _ (other ts us tu l)] at e
  have syz : localTo u (Y ^^^ Z) := (Ripple.oneSpace u).add ly lz
  obtain ⟨R,br,up,yz,fee⟩ := b.extendBase (fv _ fy ly) (fv _ fz lz) (laneOf us syz)
  obtain ⟨σ,Q,w,y,z,r,e,h,f,k⟩ := injectPair us un ly lz fy.1 fz.1 diff br
    (up.base (fv _ fy ly)) (up.base (fv _ fz lz)) yz
  have left (v) (m : localTo u v) : plus ρ σ v = σ v := by
    unfold plus;rw [a.outside _ (other ts us tu m)];bv_decide
  have zx : plus ρ σ X = 0 := by
    unfold plus;rw [x,w.outside _ (other us ts tu.symm lx)];bv_decide
  have zy := (left _ ly).trans y
  have zz := (left _ lz).trans z
  have lin := a.toLin.merge w.toLin
  have save := saveFive p ⟨fx,fy,fz,xy,n⟩ rx ry rz lin zx zy zz
  have im2 : Images F Q (plus ρ σ) := by
    intro v mv
    by_cases j : nib u v = 0
    · unfold plus;rw [w.outside _ j,show ρ v ^^^ v ^^^ v = ρ v by bv_decide]
      exact e (up.base (im _ mv))
    have av := (stageInfo p.fr).2.2.1 _ mv _ us j
    rw [left _ av];exact h _ av
  have kill (j) (a) (m : a ∈ arrivals F j) : plus ρ σ (Portals.signal F a) = 0 := by
    rcases cov _ _ m with u|u|u <;> rw [u] <;> assumption
  obtain ⟨S,v,n1⟩ := Triad.closed (N:=9) p lin r im2
    (two (ρ:=ρ) (fun v => e (up.base (d v))) f) kill (by omega)
  have := floor v;omega

end
end MC.Cut.Strip.Fold.Triad.Drop
