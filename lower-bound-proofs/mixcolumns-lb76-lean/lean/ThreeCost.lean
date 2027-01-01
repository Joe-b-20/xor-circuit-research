import ThreeServe
import MixedSeen
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Core.Trim Exterior
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
noncomputable section
variable {F : List Gate} {g h k : Gate} {x y z t u v : Code}

def pair3 (a b c t : Code) := a ^^^ b = t ∨ a ^^^ c = t ∨ b ^^^ c = t

private theorem selectEarliest (F : List Gate) (l : (helper F).length = 3) :
    ∃ g h k, (∀ a, a ∈ helper F ↔ a = g ∨ a = h ∨ a = k) ∧
      ∀ a ∈ helper F, stamp F (val g) ≤ stamp F (val a) := by
  generalize helper F = L at *
  match L with
  | [a,b,c] =>
    by_cases j : stamp F (val a) ≤ stamp F (val b) ∧ stamp F (val a) ≤ stamp F (val c)
    · exact ⟨a,b,c,by simp,by simp;omega⟩
    by_cases k : stamp F (val b) ≤ stamp F (val c)
    · exact ⟨b,a,c,by simp;grind,by simp;omega⟩
    exact ⟨c,b,a,by simp;grind,by simp;omega⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

private theorem combos (p : Valid F) (d : (direct F).length = 0)
    (e : Extras F u v) (m : t ∈ goal)
    (lst : ∀ a, a ∈ helper F ↔ a = g ∨ a = h ∨ a = k)
    (P : Code → Prop) (a : ∀ w, Solo F g w → P (code w))
    (b : ∀ w, Solo F h w → solo (code (val h)) y (code w))
    (c : ∀ w, Solo F k w → solo (code (val k)) z (code w)) :
    P t ∨ solo (code (val h)) y t ∨ solo (code (val k)) z t ∨
      pair3 (code (val g)) (code (val h)) (code (val k)) t ∨ C u v t := by
  rcases serve p d e m with j|⟨i,j,w,n,rfl⟩|⟨i,j,o,f,q⟩
  · exact .inr (.inr (.inr (.inr j)))
  · rcases (lst _).mp j with rfl|rfl|rfl
    · exact .inl (a _ n)
    · exact .inr (.inl (b _ n))
    exact .inr (.inr (.inl (c _ n)))
  right;right;right;left
  have nz : t ≠ 0 := fun r => (show (0 : Code) ∉ goal by decide) (r ▸ m)
  have u₁ : code (val i) = code (val g) ∨ code (val i) = code (val h) ∨
      code (val i) = code (val k) := by rcases (lst _).mp j with rfl|rfl|rfl <;> simp
  have u₂ : code (val o) = code (val g) ∨ code (val o) = code (val h) ∨
      code (val o) = code (val k) := by rcases (lst _).mp f with rfl|rfl|rfl <;> simp
  unfold pair3;bv_decide

private theorem pivot {a : Code} (m : C u v a) (n : a ≠ 0) :
    ∃ w, ∀ t, C u v t → C a w t := by
  rcases m with rfl|rfl|rfl
  · exact ⟨v,fun _ h => h⟩
  · exact ⟨u,by intro t h;unfold C at *;bv_decide⟩
  exact ⟨u,by intro t h;unfold C at *;bv_decide⟩

/-- Three plain helpers cannot cover six distinct short goals. If the
    earliest helper comes from a noisy pair, pivot the two extra codes
    around its value. Otherwise it can provide at most one solo goal. -/
theorem impossible (p : Valid F) (zs : ZeroStage F)
    (d : (direct F).length = 0) (r : (plainCodes F).length = 3)
    (l : (Exterior.captured F shortRows).length + (noisyCodes F).length ≤ 2) : False := by
  obtain ⟨u,v,e⟩ := extras F l
  rw [plainCodes,List.length_map] at r
  obtain ⟨g,h,k,L,f⟩ := selectEarliest F r
  have mg : g ∈ helper F := (L _).mpr (by simp)
  obtain ⟨y,b⟩ := selector p zs (g:=h) ((L _).mpr (by simp))
  obtain ⟨z,c⟩ := selector p zs (g:=k) ((L _).mpr (by simp))
  rcases firstFew p zs e mg f with a|⟨x,a⟩
  · obtain ⟨w,i⟩ := pivot a (helperData mg).2.2.2
    obtain ⟨x,A⟩ := selector p zs mg
    have H (t) (m : t ∈ goal) : mixSet (code (val g)) (code (val h)) (code (val k)) x y z w t := by
      have j := combos p d e m L (solo (code (val g)) x) A b c
      have := i t
      unfold mixSet
      unfold pair3 at j
      unfold C at j this
      grind only
    exact no_mixed _ _ _ _ _ _ _ (H _ (by decide)) (H _ (by decide))
      (H _ (by decide)) (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
      (H _ (by decide)) (H _ (by decide))
  have H (t) (m : t ∈ goal) : pick (code (val g)) (code (val h)) (code (val k)) x y z u v t := by
    have j := combos p d e m L (fun t => x = t ∧
      (sparse (code (val g) ^^^ t) ∨ row (code (val g) ^^^ t))) (fun t h => ⟨a t h,shape p zs h⟩) b c
    unfold pick
    unfold pair3 C at j
    grind only
  exact no_pick _ _ _ _ _ _ _ _ (H _ (by decide)) (H _ (by decide))
    (H _ (by decide)) (H _ (by decide)) (H _ (by decide)) (H _ (by decide))
    (H _ (by decide)) (H _ (by decide))
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Core.Trim Exterior ShortCover
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

theorem planTwo (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ∈ [(0,15,2,1,3,0,1),(0,15,2,1,4,0,0)] := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have t := tightPlan p.ok l s
  have q := fedReadyBound p s t.feed
  have r := t.stage
  have a := planFour ok l s
  simp only [mixedProfiles,List.mem_cons,List.not_mem_nil,or_false] at a ⊢
  rcases a with h|h|h|h
  · exact .inl h
  · exact .inr h
  all_goals
    simp only [profile,Prod.mk.injEq] at h
    exact (Three.impossible p (by unfold ZeroStage;omega) (by omega) (by omega) (by omega)).elim

#print axioms planTwo
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
