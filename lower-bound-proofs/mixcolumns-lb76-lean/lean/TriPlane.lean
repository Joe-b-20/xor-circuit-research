import TriLinear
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

def grids (w : Nat) : List (List Gate) :=
  let a := spread w 1
  let b := spread w 2
  let c := spread w 4
  let d := spread w 8
  [[(a,b)],[(b,c)],[(c,d)],[(a,d)],[(a,d),(a ^^^ d,b)],[(b,c),(b ^^^ c,a)]]

def drop2 (w : Nat) (Y Z : Mask) (f u : Nib) :=
  plus (project w Y f) (project w Z u)

/-- Search all dual functionals and six tiny programs for the complementary plane. -/
theorem table : ∀ w ∈ positions, w ≠ 7 → ∀ y z : Nib, y ≠ 0 → z ≠ 0 → y ≠ z →
    ∃ f u : Nib, let Y := spread w y; let Z := spread w z; let σ := drop2 w Y Z f u
    σ Y = 0 ∧ σ Z = 0 ∧ ∃ G ∈ grids w, readyList (0::inputs) G ∧
      (∀ x : Nib, σ (spread w x) ∈ G.map val ++ (0:Mask)::inputs) ∧
      G.length + bill σ ≤ 8 := by native_decide

theorem price : ∀ w ∈ positions, w ≠ 7 → ∀ y f : Nib, globalCost false f = 5 →
    bill (project w (spread w y) f) ≤ 5 := by native_decide

theorem nonzero (s : t ∈ positions) (a : localTo t X) (d : X ≠ 0) : nib t X ≠ 0 := by
  intro e;apply d;rw [←spreadEq s a,e]
  exact (show ∀ i ∈ positions, spread i 0 = 0 by native_decide) t s

theorem inputTop (b : Build F P) : (0:Mask)::inputs ⊆ top P :=
  fun _ m => List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun h => (stageInfo b.fr).1 h)

theorem start (p : Valid F) :
    ∃ P, Build [] P ∧ stage F ⊆ top P ∧ Bundle.totalCost P ≤ kept F := by
  obtain ⟨P,b,c⟩ := beginBuild p
  exact ⟨P,⟨b.wf,b.fr,b.core,(stageInfo b.fr).1,b.ready⟩,fun _ h => List.mem_cons_of_mem _ (b.cover h),c⟩

structure OnStripe (t : Nat) (ρ : Mask → Mask) : Prop extends Lin ρ where
  outside : ∀ x, nib t x = 0 → ρ x = x

theorem injectOne (p : Valid F) (s : t ∈ positions) (n : t ≠ 7)
    (a : localTo t X) (m : X ∈ stage F) (d : X ≠ 0) :
    ∃ ρ P, OnStripe t ρ ∧ ρ X = 0 ∧ Build [] P ∧ Images F P ρ ∧ Delta P ρ ∧
      Bundle.totalCost P + bill ρ ≤ kept F + 5 := by
  obtain ⟨f,h,P,b,u,v,r,c⟩ := five p s a m d
  have k := price t s n (nib t X) f r
  rw [spreadEq s a] at k
  refine ⟨project t X f,P,⟨linearProj s a f,fun _ y => off y⟩,by simp [project,h],b,v,?_,by omega⟩
  intro x;unfold project;split
  · rw [show x ^^^ X ^^^ x = X by bv_decide];exact u
  rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self

theorem injectPair (s : w ∈ positions) (n : w ≠ 7) (a : localTo w Y) (d : localTo w Z)
    (ny : Y ≠ 0) (nz : Z ≠ 0) (ne : Y ≠ Z)
    (b : Build [] P) (h : Y ∈ top P) (k : Z ∈ top P) (m : Y ^^^ Z ∈ top P) :
    ∃ σ Q, OnStripe w σ ∧ σ Y = 0 ∧ σ Z = 0 ∧ Build [] Q ∧ top P ⊆ top Q ∧
      (∀ x, localTo w x → σ x ∈ top Q) ∧ Delta Q σ ∧
      Bundle.totalCost Q + bill σ ≤ Bundle.totalCost P + 8 := by
  have e := spreadEq s a;have g := spreadEq s d
  have c := table w s n _ _ (nonzero s a ny) (nonzero s d nz)
    (fun v => ne (e.symm.trans ((congrArg (spread w) v).trans g)))
  simp only [e,g] at c
  obtain ⟨f,u,y,z,G,_,r,i,t⟩ := c
  obtain ⟨Q,q,l,o,v⟩ := runList b (inputTop b) r
  refine ⟨drop2 w Y Z f u,Q,⟨(linearProj s a f).merge (linearProj s d u),?_⟩,
    y,z,q,l,?_,?_,by omega⟩
  · intro x p;unfold drop2 plus;rw [off p,off p];bv_decide
  · intro x p;have j := i (nib w x);rw [spreadEq s p] at j;exact o j
  intro x;apply l
  have z0 : (0 : Mask) ∈ top P := List.mem_cons_self
  unfold drop2 plus project
  split <;> split
  · rw [show x ^^^ Y ^^^ (x ^^^ Z) ^^^ x ^^^ x = Y ^^^ Z by bv_decide];exact m
  · rw [show x ^^^ Y ^^^ x ^^^ x ^^^ x = Y by bv_decide];exact h
  · rw [show x ^^^ (x ^^^ Z) ^^^ x ^^^ x = Z by bv_decide];exact k
  rw [show x ^^^ x ^^^ x ^^^ x = 0 by bv_decide];exact z0
end Triad
end
end MC.Cut.Strip.Fold
