import ArchStages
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
theorem linePrice (q : Global F t T) :
    88 + (chargedArms F T).length ≤ F.length + price t (nib t T) := by
  obtain ⟨f,d,P,b,e,z,k⟩ := onePrice q.good q.pos q.lane q.st q.ne
  have fit (x) (m : x ∈ wires F) (n : x ∉ stage F) : Fits F x (project t T f x) := by
    have u := q.policy.fitAll d m n
    rw [image,mode,if_neg (show ¬shield F 8 x from fun v => by have : 8 = 7 := v.1;omega)] at u
    exact u
  have ke : Keeps (project t T f) := by
    intro i a x eq;rw [commutes q.pos q.lane f a,eq]
  have v := fitPrice (B:=repairAt 8 t f) q.good (add _ _ _) fit b z ke (by
    intro R _ inc i s l
    obtain ⟨K,g,n,x⟩ := undo (τ:=id) (f:=f) (t:=t) (primary (col i)) l
      (here _ _ (inc e)) (fun _ _ => rfl)
    exact ⟨K,g,by simp [repairAt,n],fun _ m => x _ m⟩)
  rw [globalCount _ q.pos] at v
  have sub : chargedArms F T ⊆ F.filter (freeMap F (project t T f)) := by
    intro g m
    obtain ⟨u,w⟩ := List.mem_filter.mp m
    obtain ⟨n,r⟩ := of_decide_eq_true w
    refine List.mem_filter.mpr ⟨u,decide_eq_true ⟨n,?_⟩⟩
    rcases r with l|l
    · left;simp [l,project,d]
    right;left;simp [l,project,d]
  have := subLen ((gatesND q.good.fr).filter _) sub;unfold chargedArms;omega

theorem planePrice (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (tw : t ≠ w)
    (z : ∀ r, ∀ k ∈ arrivals F r, plane X Y (signal F k)) :
    88 + (F.filter (zeroGate F X Y)).length ≤ F.length + price t (nib t X) + price w (nib w Y) := by
  obtain ⟨f,u,c,l,P,d,px,py,img,k⟩ := twoPrices p a b m n x y nx ny tw
  obtain ⟨hx,hy⟩ := zeroBoth a b tw m n c l
  let R := double t w X Y f u
  have ke : Keeps R := by
    intro i s e eq
    have A := (commutes a m f s e).trans (congrArg (project t X f) eq)
    have B := (commutes b n u s e).trans (congrArg (project w Y u) eq)
    unfold R double;unfold seeAt at A B eq ⊢;bv_decide
  have j := fitPrice (B:=fun i => repairAt 8 t f i + repairAt 8 w u i)
    p (doubleAdd t w X Y f u) (fun _ => doubleFits p a b m n z hx hy) d img ke (by
      intro Q _ inc i _ li
      obtain ⟨A,ll,aa,cc⟩ := undo (τ:=project w Y u) (f:=f) (t:=t) (primary (col i))
        li (here Q i (inc px)) (by intro x _;unfold double;unfold project;split <;> bv_decide)
      obtain ⟨B,zz,bb,jj⟩ := undo (τ:=id) (f:=u) (t:=w) (primary (col i))
        cc (List.mem_append_right _ (here Q i (inc py))) (fun _ _ => rfl)
      refine ⟨B ++ A,appendRuns ll zz,?_,?_⟩
      · simp [List.length_append,aa,bb,repairAt,Nat.add_comm]
      intro x j;rw [List.map_append,List.append_assoc];exact jj _ j)
  rw [sumDouble a b] at j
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

end Bridge

end
end MC.Cut.Strip.Fold
