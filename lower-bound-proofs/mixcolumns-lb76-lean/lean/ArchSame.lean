import ArchPivots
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
namespace Bridge
theorem sameStage (p : Valid F) (a : t ∈ positions) (m : localTo t X) (n : localTo t Y)
    (x : X ∈ stage F) (y : Y ∈ stage F) (nx : X ≠ 0) (ny : Y ≠ 0) (xy : X ≠ Y) :
    ∃ f u, let R := double t t X Y f u
           R X = 0 ∧ R Y = 0 ∧ ∃ P, Build [] P ∧ Images F P R ∧
             X ∈ top P ∧ Y ∈ top P ∧ X ^^^ Y ∈ top P ∧ Bundle.totalCost P + Ripple.changed R ≤ kept F + samePrice t (nib t X) (nib t Y) := by
  have inj (x y) (h : localTo t x) (k : localTo t y) (e : nib t x = nib t y) : x = y :=
    (spreadEq a h).symm.trans ((congrArg (Replay.spread t) e).trans (spreadEq a k))
  have w := checkAll t a (nib t X) (nib t Y)
    (fun h => nx (inj X 0 m (by simp [localTo]) (h.trans (nib0 t).symm)))
    (fun h => ny (inj Y 0 n (by simp [localTo]) (h.trans (nib0 t).symm)))
    (fun h => xy (inj X Y m n h))
  obtain ⟨f,u,w⟩ := w
  unfold checked at w;dsimp only at w
  rw [spreadEq a m,spreadEq a n] at w
  obtain ⟨hx,hy,g,l,all,k⟩ := w
  obtain ⟨P,c,j⟩ := beginBuild p
  have sub : X :: Y :: (0:Mask)::inputs ⊆ top P := by
    apply List.cons_subset.mpr
    refine ⟨List.mem_cons_of_mem _ (c.cover x),List.cons_subset.mpr ⟨List.mem_cons_of_mem _ (c.cover y),?_⟩⟩
    exact fun _ h => List.mem_cons.mpr
      ((List.mem_cons.mp h).imp_right fun i => (stageInfo c.fr).1 i)
  obtain ⟨U,b,_,o,v⟩ := runList c sub g
  have d : Build [] U := ⟨b.wf,b.fr,b.core,(stageInfo b.fr).1,b.ready⟩
  refine ⟨f,u,hx,hy,U,d,?_,List.mem_cons_of_mem _ (b.cover x),List.mem_cons_of_mem _ (b.cover y),
    o (List.contains_iff_mem.mp l),by omega⟩
  intro r s
  by_cases e : nib t r = 0
  · have l : r ∈ top U := List.mem_cons_of_mem _ (b.cover s)
    simpa [double,project,e,dot] using l
  have j := List.all_eq_true.mp all (nib t r) (allKeys _)
  rw [spreadEq a ((stageInfo p.fr).2.2.1 _ s t a e)] at j
  exact o (List.contains_iff_mem.mp j)

theorem sharedPrice (p : Valid F) (a : t ∈ positions) (m : localTo t X) (n : localTo t Y)
    (x : X ∈ stage F) (y : Y ∈ stage F) (nx : X ≠ 0) (ny : Y ≠ 0)
    (xy : X ≠ Y) (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) :
    88 + (F.filter (zeroGate F X Y)).length ≤ F.length + samePrice t (nib t X) (nib t Y) := by
  obtain ⟨f,u,hx,hy,P,d,img,px,py,pxy,k⟩ := sameStage p a m n x y nx ny xy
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
  unfold Ripple.changed at k;unfold R at j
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


theorem shared81 (p : Valid F) (a : t ∈ positions) (m : localTo t X) (n : localTo t Y)
    (x : X ∈ stage F) (y : Y ∈ stage F) (nx : X ≠ 0) (ny : Y ≠ 0)
    (xy : X ≠ Y) (nt : t ≠ 7) (z : InPlane F X Y) :
    81 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  have k := sharedPrice p a m n x y nx ny xy z
  have v := planeTwo p (by omega) a a m n nt nt z
  rw [samePrice,if_neg nt] at k;split at k <;> omega
end Bridge

end
end MC.Cut.Strip.Fold
