import TriPlane
import TriSavings
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

structure Data (F : List Gate) (t w : Nat) (X Y Z : Mask) : Prop where
  valid : Valid F
  first : t ∈ positions
  second : w ∈ positions
  x : localTo t X
  y : localTo w Y
  z : localTo w Z
  fx : Foreign F X
  fy : Foreign F Y
  fz : Foreign F Z
  fyz : Foreign F (Y ^^^ Z)
  ind : X ≠ Y ∧ ¬Portals.plane X Y Z
  covers : ∀ j, ∀ a ∈ arrivals F j, Portals.signal F a = X ∨
    Portals.signal F a = Y ∨ Portals.signal F a = Z ∨ Portals.signal F a = Y ^^^ Z

theorem Data.eq0 (q : Data F t w X Y Z) (l : Lin ρ) (x : ρ X = 0) (y : ρ Y = 0)
    (z : ρ Z = 0) : ∀ j, ∀ a ∈ arrivals F j, ρ (Portals.signal F a) = 0 := by
  intro j a m
  rcases q.covers _ _ m with e|e|e|e <;> rw [e]
  · exact x
  · exact y
  · exact z
  rw [l.linear,y,z];rfl

theorem Data.st (q : Data F t w X Y Z) :
    X ∈ stage F ∧ Y ∈ stage F ∧ Z ∈ stage F ∧ Y ^^^ Z ∈ stage F :=
  ⟨RankEdit.Pair.present q.valid q.fx,RankEdit.Pair.present q.valid q.fy,
   RankEdit.Pair.present q.valid q.fz,RankEdit.Pair.present q.valid q.fyz⟩

theorem Data.neq (q : Data F t w X Y Z) : Y ≠ Z := by
  have := q.fyz.1;bv_decide

theorem Data.pair (q : Data F t w X Y Z) (n : w ≠ 7) :
    ∃ σ Q, OnStripe w σ ∧ σ Y = 0 ∧ σ Z = 0 ∧ Build [] Q ∧ stage F ⊆ top Q ∧ Images F Q σ ∧
      Delta Q σ ∧ Bundle.totalCost Q + bill σ ≤ kept F + 8 := by
  obtain ⟨P,b,i,c⟩ := start q.valid
  obtain ⟨_,u,v,k⟩ := q.st
  obtain ⟨σ,Q,l,h,g,r,e,a,d,o⟩ := injectPair q.second n q.y q.z q.fy.1 q.fz.1 q.neq b (i u) (i v) (i k)
  refine ⟨σ,Q,l,h,g,r,i.trans e,?_,d,by omega⟩
  intro x m
  by_cases z : nib w x = 0
  · rw [l.outside _ z];exact e (i m)
  exact a _ ((stageInfo q.valid.fr).2.2.1 _ m _ q.second z)

/-- Two distinct ordinary stripes. The two maps act separately on every stage value. -/
theorem distinctOrdinary (q : Data F t w X Y Z) (n : t ≠ 7) (o : w ≠ 7) (ne : t ≠ w) :
    Charge F 10 := by
  obtain ⟨mx,my,mz,myz⟩ := q.st
  obtain ⟨ρ,P,a,x,b,img,d,c⟩ := injectOne q.valid q.first n q.x mx q.fx.1
  have fv (v) (m : v ∈ stage F) (l : localTo w v) : v ∈ top P := by
    have e := img v m
    rwa [a.outside _ (other q.first q.second ne l)] at e
  have syz : localTo w (Y ^^^ Z) := (Ripple.oneSpace w).add q.y q.z
  obtain ⟨σ,Q,l,y,z,r,e,h,f,k⟩ := injectPair q.second o q.y q.z q.fy.1 q.fz.1 q.neq b
    (fv _ my q.y) (fv _ mz q.z) (fv _ myz syz)
  have left (v) (m : localTo w v) : plus ρ σ v = σ v := by
    unfold plus;rw [a.outside _ (other q.first q.second ne m)];bv_decide
  have zx : plus ρ σ X = 0 := by
    unfold plus;rw [x,l.outside _ (other q.second q.first ne.symm q.x)];bv_decide
  have zy := (left _ q.y).trans y
  have zz := (left _ q.z).trans z
  have w1 := a.toLin.merge l.toLin
  have save := save3 q.valid q.second q.y q.z q.fy q.fz q.fyz w1 zy zz
  refine closed q.valid w1 r ?_ (two (ρ:=ρ) (fun v => e (d v)) f)
    (q.eq0 w1 zx zy zz) (by omega)
  intro v mv
  by_cases j : nib w v = 0
  · unfold plus;rw [l.outside _ j,show ρ v ^^^ v ^^^ v = ρ v by bv_decide];exact e (img _ mv)
  have av := (stageInfo q.valid.fr).2.2.1 _ mv _ q.second j
  rw [left _ av];exact h _ av

end Triad
end
end MC.Cut.Strip.Fold
