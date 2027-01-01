import ArchProjection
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
theorem narrowMixed (q : Mixed F r 7 s w X Y f) (k : narrow r 7 i)
    (m : x ∈ (targets F r 7).map (project w Y f)) : localTo i x := by
  obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,u,n,a,b,e,l,rfl,z,j,v,d,g⟩ := originTarget q.zone h
  have G := bandGap q.ok q.left u n b e l z
  have t1 : Portals.view j 7 := by
    by_cases h : seeAt j y = y
    · apply Classical.byContradiction;intro no
      have U := (viewLaw v q.left.pos q.left.lane).trans (if_neg no)
      apply q.left.ne;unfold Flow.rest seeAt at G h U;bv_decide
    have J := (q.cover _ (known q.ok v u n g h)).resolve_left d
    have H := uniformGap q.ok q.right u n v J g h
    apply Classical.byContradiction;intro no
    have U := (viewLaw v q.left.pos q.left.lane).trans (if_neg no)
    have V := stripeApart q.left.pos q.right.pos q.distinct
    have e1 := q.left.lane
    have e2 := q.right.lane
    apply q.left.ne;unfold localTo at e1 e2;unfold Flow.rest seeAt at G H U;bv_decide
  rw [←commutes q.right.pos q.right.lane f b]
  have o := q.clear v d u n g
  have t2 := k a b e j v d t1
  unfold seeAt at o;unfold localTo seeAt;bv_decide

theorem supplyMixed (q : Mixed F r 7 s w X Y f) (nf : ¬Forked F r)
    (a : Build [] P) (img : Images F P (project w Y f))
    (c : globalCost false f = 5) (rich : Rich F) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (targets F r 7).map (project w Y f) ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  have n : (targets F r 7).length ≤ 2 :=
    Nat.le_trans (q.zone.count nf) (Nat.le_of_eq q.left.count)
  by_cases eq : r = 2
  · subst r;exact projected rich q.right.pos a img q.hit c n (fun _ => q.lanes)
  have h : ∃ i ∈ positions, narrow r 7 i := by
    obtain ⟨i,u,b⟩ := List.any_eq_true.mp (q.left.hiddenGroup' q.ok)
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at b
    rw [←b.1] at eq ⊢
    exact (show ∀ j ∈ positions, block j ≠ 2 → Portals.view j 7 = false →
      ∃ i ∈ positions, narrow (block j) 7 i by native_decide) _ u eq b.2
  obtain ⟨i,m,l⟩ := h
  obtain ⟨Q,d,v,y,u⟩ := keepBoth a (I:=(targets F r 7).map (project w Y f))
    (by simpa using n) ⟨i,m,fun _ => narrowMixed q l⟩
  exact ⟨Q,d,v,y,by omega⟩
theorem mixedPrice (p : Valid F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r 7 X) (c : Uniform F s w Y) (nf : ¬Forked F r) (rich : Rich F)
    (h : w ≠ 7) : 78 + (chargedArms F Y).length ≤ F.length := by
  obtain ⟨f,u,P,a,y,img,cost,cap⟩ := five p c.pos c.lane c.st c.ne
  have q : Mixed F r 7 s w X Y f := ⟨p,b,c,k,lastHidden b p,Ne.symm h,u⟩
  obtain ⟨Q,d,inc,m,j⟩ := supplyMixed q nf a img cost rich
  have v : Keeps (project w Y f) := by
    intro i z x eq;rw [commutes c.pos c.lane f z,eq]
  have z := priceFrom (B:=repairAt 8 w f) p (add _ _ _) q.align
    (q.edge nf m) d (fun _ h => inc (img _ h)) v (by
      intro R _ rz i si l
      obtain ⟨K,g,n,x⟩ := undo (τ:=id) (f:=f) (t:=w) (primary (col i)) l
        (here _ _ (rz (inc y))) (fun _ _ => rfl)
      exact ⟨K,g,by simp [repairAt,n],fun _ m => x _ m⟩)
  rw [globalCount _ c.pos,show (w == 7) = false by simp [h]] at z
  have := q.discount
  omega

end Bridge

end
end MC.Cut.Strip.Fold
