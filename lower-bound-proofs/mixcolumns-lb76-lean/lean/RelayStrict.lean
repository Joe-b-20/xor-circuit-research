import RelayFive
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

/-- The right hand block may fork. Only the left hand block needs the
bound on the number of boundary targets. -/
theorem strictHybrid (p : Valid F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (nf : ¬Forked F r) (o : Hidden r t)
    (tw : t ≠ w) (h : w ≠ 7) : 79 ≤ F.length := by
  obtain ⟨f,u,P,a,y,img,cost,cap⟩ := five p c.pos c.lane c.st c.ne
  have q : Hybrid F r t s w X Y f := ⟨p,b,c,k,o,tw,u⟩
  obtain ⟨Q,d,inc,m,j⟩ := supplyList a (I:=(targets F r t).map (project w Y f)) (by
    intro x z0
    obtain ⟨_,z,rfl⟩ := List.mem_map.mp z0
    obtain ⟨g,n,l,i,si,e,_,rfl,_,j,v,rj,use⟩ := originTarget q.zone z
    rw [←commutes c.pos c.lane f si]
    exact Flow.overlap si v (fun z => rj (z.symm.trans e)) (q.clear v rj n l use))
  have v : Keeps (project w Y f) := by
    intro i z x eq;rw [commutes c.pos c.lane f z,eq]
  have z := priceFrom (B:=repairAt 8 w f) p (add _ _ _) q.align
    (q.edge nf m) d (fun _ h => inc (img _ h)) v (by
      intro R _ rz i si l
      obtain ⟨K,g,n,x⟩ := undo (τ:=id) (f:=f) (t:=w) (primary (col i)) l
        (here _ _ (rz (inc y))) (fun _ _ => rfl)
      exact ⟨K,g,by simp [repairAt,n],fun _ m => x _ m⟩)
  rw [globalCount _ c.pos,show (w == 7) = false by simp [h]] at z
  rw [List.length_map] at j
  have := q.discount
  have := q.zone.count nf
  have := b.count
  omega

theorem lastHidden (b : Band F r 7 X) (p : Valid F) : Hidden r 7 := by
  have z : ∀ i ∈ positions, ∀ j ∈ positions, block i = block j → ¬Portals.view i 7 →
      ¬Portals.view j 7 := by native_decide
  obtain ⟨i,u,v⟩ := List.any_eq_true.mp (b.hiddenGroup' p)
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
  exact fun _ j d => z _ u _ j (v.1.trans d.symm) (by simp [v.2])

theorem forceSeven (p : Valid F) (l : F.length ≤ 77)
    (b : Band F r t X) (c : Band F s w Y) (a : r ∈ affected F) (d : s ∈ affected F)
    (e : r ≠ s) (k : ∀ i ∈ affected F, i = r ∨ i = s) (nf : ¬Forked F r) : w = 7 := by
  by_cases h : w = 7
  · exact h
  obtain ⟨_,_,_,z⟩ := twoBands p l b c a d e k nf
  obtain ⟨_,rfl,_⟩ := z h
  have := strictHybrid p k b c nf (lastHidden b p) (Ne.symm h) h
  omega

def refined93 (F : List Gate) (r s t : Nat) (X : Mask) :=
  ((arrivals F s).length = 1 ∧ Forked F s) ∨
  (∃ Y, Band F s 7 Y ∧ X ≠ Y ∧
    ((r,s,t,7) ∈ remaining ∨ (s,r,7,t) ∈ remaining) ∧ Forked F s) ∨
  ThreeWay F s

theorem At93.refined (q : At93 F r s) (p : Valid F) (l : F.length ≤ 77) :
    ∃ t X, Band F r t X ∧ ¬Forked F r ∧ refined93 F r s t X := by
  obtain ⟨t,X,b,n,y⟩ := q.shape p l
  refine ⟨t,X,b,n,?_⟩
  rcases y with a|⟨w,Y,c,d,h,e,_⟩|u
  · exact .inl a
  · have := forceSeven p l b c q.left q.right q.rs q.cover n
    subst w;exact .inr (.inl ⟨Y,c,d,h,e⟩)
  exact .inr (.inr u)

end
end MC.Cut.Strip.Fold
