import LightTriple
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Z and W are either the two operands of a mixed entry, or the two
generators of a triangle. -/
structure Pair (F : List Gate) (k v w : Nat) (Z W : Mask) : Prop where
  fz : Foreign F Z
  fw : Foreign F W
  vp : v ∈ positions
  wp : w ∈ positions
  lz : localTo v Z
  lw : localTo w W
  imports : ∀ a ∈ arrivals F k, Portals.plane Z W (signal F a)

def Four (X Y Z W : Mask) :=
  X ≠ Y ∧ ¬Portals.plane X Y Z ∧ ¬Portals.plane X Y W ∧ ¬Portals.plane X Y (Z ^^^ W)

theorem gone (l : Lin ρ) (x : ρ X = 0) (y : ρ Y = 0)
    (h : Portals.plane X Y Z) : ρ Z = 0 := by
  rcases h with e|e|e|e <;> rw [e]
  · exact l.zero
  · exact x
  · exact y
  rw [l.linear,x,y];rfl

namespace Frame
variable (q : Frame F r s k t u X Y)
include q

theorem away (e : X = Y) (j) (d : j ≠ k) (a) (m : a ∈ arrivals F j) : signal F a = X := by
  rcases q.cover _ _ m with h|h|h
  · exact q.bx.imports _ (h ▸ m)
  · exact (q.byy.imports _ (h ▸ m)).trans e.symm
  contradiction

theorem pairRank (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7) (wn : w ≠ 7)
    (d : X ≠ Y) (y : Pair F k v w Z W) : Four X Y Z W := by
  have all (ρ) (l : Lin ρ) (x : ρ X = 0) (h : ρ Y = 0) (z : ρ Z = 0) (b : ρ W = 0) :=
    q.vanish x h (fun _ m => gone l z b (y.imports _ m))
  refine ⟨d,?_,?_,?_⟩
  · intro h;apply q.ordinaryTriple tn un wn d y.wp y.lw y.fw
    exact fun _ l x k w => all _ l x k (gone l x k h) w
  · intro h;apply q.ordinaryTriple tn un vn d y.vp y.lz y.fz
    exact fun _ l x k z => all _ l x k z (gone l x k h)
  intro h;apply q.ordinaryTriple tn un vn d y.vp y.lz y.fz
  intro ρ l x k z
  have g := gone l x k h
  rw [l.linear,z] at g
  exact all _ l x k z (by bv_decide)

theorem mixedNe (tn : t ≠ 7) (y : Pair F k v w Z W) (vw : v ≠ w)
    (cov : ∀ a ∈ arrivals F k, signal F a = Z ^^^ W)
    (foreign : ∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z ∨ z = W) : X ≠ Y := by
  intro e
  have o := RankEdit.Pair.force (X:=X) (Y:=Z) (Z:=W) q.rank (fun z h => by
    rcases foreign z h with g|g|g|g <;> simp [g,←e])
  apply Drop.discharge (s:=k) (t:=t) (u:=v) (v:=w) (X:=X) (Y:=Z) (Z:=W) (F:=F)
    historical.cost _ (by have := q.small;omega)
  exact ⟨q.ok,q.bx.pos,y.vp,y.wp,vw,tn,q.bx.lane,y.lz,y.lw,q.fx,y.fz,y.fw,
    o.1,fun h => o.2 (.inr (.inl h.symm)),cov,q.away e⟩

theorem triangleNe (tn : t ≠ 7) (vn : v ≠ 7) (y : Pair F k v v Z W)
    (sum : Foreign F (Z ^^^ W)) (st : ∀ a ∈ arrivals F k, signal F a ∈ stage F) : X ≠ Y := by
  intro e
  have all (j) (a) (m : a ∈ arrivals F j) :
      signal F a = X ∨ signal F a = Z ∨ signal F a = W ∨ signal F a = Z ^^^ W := by
    by_cases h : j = k
    · subst j;exact .inr ((y.imports _ m).resolve_left (arrival.mp m).2.2.2)
    exact .inl (q.away e j h a m)
  have ind := RankEdit.Pair.force (X:=X) (Y:=Z) (Z:=W) q.rank (fun z h => by
    rcases q.pureCases st z h with g|g|⟨a,m,rfl⟩
    · exact .inl g
    · exact .inl (g.trans e.symm)
    exact all _ _ m)
  have data : Data F t v X Z W :=
    ⟨q.ok,q.bx.pos,y.vp,q.bx.lane,y.lz,y.lw,q.fx,y.fz,y.fw,sum,ind,all⟩
  have c : Charge F 10 := by
    by_cases h : t = v
    · subst v;exact sameOrdinary data tn
    exact distinctOrdinary data tn vn h
  obtain ⟨P,ok,l⟩ := c;have := Bundle.cost88 ok;have := q.small;omega
end Frame
end
end MC.Cut.Strip.Fold.Triad.Three95
