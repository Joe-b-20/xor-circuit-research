import TriCube
import TriHybrid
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

/-- Local assumptions on the two lists of entries. -/
structure Pattern (F : List Gate) (r s t w : Nat) (X : Mask) : Prop where
  rich : Rich F ∨ F.length ≤ 76
  cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s
  nf : ¬Forked F r
  ng : ¬Forked F s
  first : t ∈ positions
  second : w ∈ positions
  x : localTo t X
  st : X ∈ stage F
  count : (arrivals F r).length = 2
  left : ∀ a ∈ arrivals F r, Portals.signal F a = X
  right : Ripple.InStripe F s w
  pure : ∀ a ∈ arrivals F s, Portals.signal F a ∈ stage F
  triangle : ∃ a b c, arrivals F s = [a,b,c] ∧
    Portals.signal F a ^^^ Portals.signal F b ^^^ Portals.signal F c = 0

theorem Pattern.nonempty (k : Pattern F r s t w X) : ∃ a, a ∈ arrivals F r := by
  apply List.exists_mem_of_ne_nil;intro e;have := k.count;rw [e] at this;contradiction

theorem Pattern.data (k : Pattern F r s t w X) (p : Valid F) (ind : Independent3 F) :
    ∃ Y Z, Data F t w X Y Z ∧ ∀ a ∈ arrivals F s,
      Portals.signal F a = Y ∨ Portals.signal F a = Z ∨ Portals.signal F a = Y ^^^ Z := by
  obtain ⟨d,l⟩ := k.nonempty
  obtain ⟨a,b,c,h,z⟩ := k.triangle
  have fa : a ∈ arrivals F s := by simp [h]
  have fb : b ∈ arrivals F s := by simp [h]
  have fc : c ∈ arrivals F s := by simp [h]
  have w1 : Portals.signal F c = Portals.signal F a ^^^ Portals.signal F b := by bv_decide
  have rgt (v) (m : v ∈ arrivals F s) : Portals.signal F v = Portals.signal F a ∨
      Portals.signal F v = Portals.signal F b ∨ Portals.signal F v = Portals.signal F a ^^^ Portals.signal F b := by
    simp only [h,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr w1)
  have cov (j) (v) (m : v ∈ arrivals F j) : Portals.signal F v = X ∨
      Portals.signal F v = Portals.signal F a ∨ Portals.signal F v = Portals.signal F b ∨
      Portals.signal F v = Portals.signal F a ^^^ Portals.signal F b := by
    rcases k.cov _ _ m with e|e
    · exact .inl (k.left _ (e ▸ m))
    exact .inr (rgt _ (e ▸ m))
  have fx : Foreign F X := (k.left _ l) ▸ RankEdit.Pair.stageForeign p l ((k.left _ l).symm ▸ k.st)
  have fm (v) (m : v ∈ arrivals F s) := RankEdit.Pair.stageForeign p m (k.pure _ m)
  refine ⟨_,_,⟨p,k.first,k.second,k.x,k.right _ fa,k.right _ fb,fx,fm _ fa,fm _ fb,
    w1 ▸ fm _ fc,RankEdit.Pair.force ind ?_,cov⟩,rgt⟩
  rintro x ⟨ne,j,v,m,u⟩
  have st : Portals.signal F v ∈ stage F := by
    rcases k.cov _ _ m with e|e
    · rw [k.left v (e ▸ m)];exact k.st
    exact k.pure _ (e ▸ m)
  rw [RankEdit.Pair.stageArm p m st ne u];exact cov _ _ m

theorem triangleCost (p : Valid F) (ind : Independent3 F) (k : Pattern F r s t w X)
    (away : ∃ j, ∃ a ∈ arrivals F j, ¬localTo 7 (Portals.signal F a)) :
    Charge F 10 ∨ (F.length ≤ 76 ∧ Charge F 11) := by
  obtain ⟨Y,Z,q,right⟩ := k.data p ind
  obtain ⟨b,mb⟩ := k.nonempty
  obtain ⟨a,o,c,y,_⟩ := k.triangle
  have first (j) (m : j ∈ arrivals F r) : localTo t (Portals.signal F j) := by
    rw [k.left _ m];exact k.x
  by_cases n : t = 7
  · subst t
    have h : w ≠ 7 := by
      rintro rfl
      obtain ⟨i,v,m,z⟩ := away
      rcases k.cov _ _ m with e|e
      · exact z (first _ (e ▸ m))
      exact z (k.right _ (e ▸ m))
    obtain ⟨σ,Q,l,g,f,u,inc,img,d,pr⟩ := q.pair h
    have sol : Solo F r σ := by
      refine ⟨district p first mb,k.nf,l.toLin,
        fun _ e => l.outside _ (other k.second k.first h e),?_⟩
      intro j ne v m
      have e := (k.cov _ _ m).resolve_left ne
      rcases right _ (e ▸ m) with e|e|e <;> rw [e]
      · exact g
      · exact f
      rw [l.linear,g,f];rfl
    have z := save3 p k.second q.y q.z q.fy q.fz q.fyz l.toLin g f
    rcases k.rich with rich | low
    · exact .inl (sol.finish (N:=5) u img d mb (.inr ⟨by decide,Nat.le_of_eq k.count,inc,rich⟩) (by omega))
    exact .inr ⟨low,sol.finishBudget (N:=6) u img d mb (.inl ⟨by decide,by rw [k.count];decide⟩) (by omega)⟩
  left
  by_cases h : w = 7
  · subst w
    obtain ⟨ρ,P,l,g,u,img,d,pr⟩ := injectOne p k.first n k.x k.st q.fx.1
    have m : a ∈ arrivals F s := by simp [y]
    have sol : Solo F s ρ := by
      refine ⟨district p k.right m,k.ng,l.toLin,
        fun _ e => l.outside _ (other k.first k.second n e),?_⟩
      intro j ne v mv
      have e := (k.cov _ _ mv).resolve_right ne
      rw [k.left _ (e ▸ mv),g]
    have z := save1 p q.fx g
    exact sol.finish (N:=6) u img d m (.inl ⟨by decide,by simp [y]⟩) (by omega)
  by_cases eq : t = w
  · subst w;exact sameOrdinary q n
  exact distinctOrdinary q n h eq

def Floor88 := ∀ {Q : Bundle.Plan}, Bundle.Valid Q → 88 ≤ Bundle.totalCost Q

theorem triangle78 (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (k : Pattern F r s t w X) : 78 ≤ F.length := by
  by_cases l : F.length ≤ 77
  · rcases triangleCost p ind k (RankEdit.outside77 p l) with ⟨R,b,h⟩|⟨_,R,b,h⟩ <;> have := floor b <;> omega
  omega

end Triad
end
end MC.Cut.Strip.Fold
