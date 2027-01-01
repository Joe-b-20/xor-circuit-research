import RelaySame
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
variable {w : Nat} {X Y : Mask}

theorem planeSame (p : Valid F) (a : t ∈ positions) (m : localTo t X) (n : localTo t Y)
    (x : X ∈ stage F) (y : Y ∈ stage F) (nx : X ≠ 0) (ny : Y ≠ 0)
    (xy : X ≠ Y) (nt : t ≠ 7) (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) :
    78 + (F.filter (zeroGate F X Y)).length ≤ F.length := by
  obtain ⟨f,u,hx,hy,P,d,img,px,py,pxy,k⟩ := oneStagePlane p a m n x y nx ny xy
  let R := double t t X Y f u
  have ke : Keeps R := by
    intro i s e eq
    have A := (commutes a m f s e).trans (congrArg (project t X f) eq)
    have B := (commutes a n u s e).trans (congrArg (project t Y u) eq)
    unfold R double;unfold seeAt at A B eq ⊢;bv_decide
  have j := fitPrice (B:=damages R)
    p (doubleAdd t t X Y f u) (fun _ => doubleFits p a a m n z hx hy) d img ke (by
      intro Q _ inc i _ li
      have keys (x) (_ : x ∈ wrong R i) : diff R x ∈ Bundle.stock Q i := by
        apply Harbor.here Q i
        apply inc
        have v : plane X Y (diff R x) := by
          unfold Harbor.diff R double project plane
          split <;> split <;> bv_decide
        rcases v with e|e|e|e <;> rw [e]
        · exact List.mem_cons_self
        · exact px
        · exact py
        exact pxy
      simpa using (byKeys (G:=[]) (ρ:=R) li True.intro keys))
  have v := eightChanged a nt f u X Y
  unfold Ripple.changed at v;unfold R at j
  have cov (g) (a : zeroGate F X Y g) : freeMap F R g := by
    have kill (x) (m : plane X Y x) : R x = 0 := by
      rcases m with h|h|h|h <;> rw [h] <;> unfold R
      · simp [double,project,dot,nib0]
      · exact hx
      · exact hy
      rw [doubleAdd,hx,hy];simp
    obtain ⟨r,w⟩ := of_decide_eq_true a
    exact decide_eq_true ⟨r,w.imp (kill _) (fun o => o.imp (kill _) (kill _))⟩
  have v1 : F.filter (zeroGate F X Y) ⊆ F.filter (freeMap F R) := fun _ m =>
    List.mem_filter.mpr ((List.mem_filter.mp m).imp_right (cov _))
  have q := subLen ((gatesND p.fr).filter _) v1
  unfold R at q;omega

/-- One bound whether the two directions occupy the same stripe or two
different stripes. The two masks may be reused in any number of blocks. -/
theorem planeBound (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (xy : X ≠ Y) (nt : t ≠ 7) (nw : w ≠ 7)
    (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) :
    78 + (F.filter (zeroGate F X Y)).length ≤ F.length := by
  by_cases h : t = w
  · subst w;exact planeSame p a m n x y nx ny xy nt z
  exact planeOrdinary p a b m n x y nx ny h nt nw z

theorem common82 (p : Valid F) (b : Band F r t X) (c : Band F s w Y)
    (k : ∀ h ∈ affected F, h = r ∨ h = s)
    (a : t ≠ 7) (d : w ≠ 7) : 82 ≤ F.length := by
  by_cases eq : X = Y
  · have all : Global F t X := by
      refine ⟨p,b.st,b.pos,b.lane,b.ne,?_⟩
      intro i _ m
      rcases k i (affectedOf p m) with h|h
      · rw [h] at m;exact b.imports _ m
      rw [h] at m;exact (c.imports _ m).trans eq.symm
    have := all.ordinary a;omega
  have z : ∀ r, ∀ l ∈ arrivals F r, plane X Y (signal F l) := by
    intro i l h
    rcases k _ (affectedOf p h) with e|e
    · rw [e] at h;exact .inr (.inl (b.imports _ h))
    rw [e] at h;exact .inr (.inr (.inl (c.imports _ h)))
  have h := planeBound p b.pos c.pos b.lane c.lane b.st c.st b.ne c.ne eq a d z
  have := saveFour p b c eq;omega

end
end MC.Cut.Strip.Fold
