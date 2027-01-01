import SpanPorts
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
variable {U V : Mask → Prop}

def together (U V : Mask → Prop) (x : Mask) :=
  ∃ a b, U a ∧ V b ∧ x = a ^^^ b

theorem jointSpace (u : Space U) (v : Space V) : Space (together U V) := by
  refine ⟨⟨0,0,u.zero,v.zero,by simp⟩,?_⟩
  rintro _ _ ⟨a,b,h,k,rfl⟩ ⟨c,d,m,n,rfl⟩
  exact ⟨_,_,u.add h m,v.add k n,by bv_decide⟩

theorem pairsFor (L : Word)
    (a : ∀ x ∈ L, ∃ y ∈ I, ∃ z ∈ I, Harbor.diff ρ x = y ^^^ z) :
    ∃ K : List Gate, containsAll I K ∧ K.length = L.length ∧ ∀ x ∈ L, Harbor.diff ρ x ∈ K.map val := by
  induction L with
  | nil => exact ⟨[],True.intro,rfl,by simp⟩
  | cons x L ih =>
    obtain ⟨K,w,h,d⟩ := ih (fun _ m => a _ (List.mem_cons_of_mem _ m))
    obtain ⟨y,u,z,v,k⟩ := a _ List.mem_cons_self
    refine ⟨(y,z)::K,⟨List.mem_append_right _ u,List.mem_append_right _ v,w⟩,congrArg Nat.succ h,?_⟩
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · rw [k];exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (d _ m)

theorem doublePatch (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (u : Port F r U) (v : Port F s V) (a : j ∈ positions) :
    Patch F ρ j (damages ρ j + damages ρ j) := by
  have z := projectedError p q e a (jointSpace u.space v.space) (by
    intro i g h
    rcases k _ (affectedOf p h.1) with d|d
    · exact ⟨_,0,u.atEntry _ (by rw [←d];exact h.1),v.space.zero,by simp⟩
    exact ⟨0,_,u.space.zero,v.atEntry _ (by rw [←d];exact h.1),by simp⟩)
  have c (x) (m : x ∈ wrong ρ j) : ∃ y ∈ stockFor F ρ j, ∃ w ∈ stockFor F ρ j,
      Harbor.diff ρ x = y ^^^ w := by
    obtain ⟨y,w,h,b,t⟩ := z x (List.mem_filter.mp m).1
    exact ⟨_,onShelf _ _ _ (List.mem_cons.mp (u.supplies _ h)),_,
      onShelf _ _ _ (List.mem_cons.mp (v.supplies _ b)),t⟩
  obtain ⟨K,w,h,t⟩ := pairsFor _ c
  rw [show damages ρ j + damages ρ j = K.length + damages ρ j by rw [h];rfl]
  exact byKeys (fun _ m => haveOutput p ρ a m) w (fun _ m => List.mem_append_left _ (t _ m))

def collision (r s : Nat) := (r = 2 ∧ s = 5) ∨ (r = 5 ∧ s = 2)
instance (r s : Nat) : Decidable (collision r s) := by unfold collision;infer_instance

theorem simplePatch (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s) (u : Port F r U) (v : Port F s V)
    (a : j ∈ positions) (w : ¬(collision r s ∧ j = 4)) :
    OnHand F ρ j := by
  by_cases b : ∀ i g, Impact F 7 j i g → block i = r
  · exact u.hand p q e a b
  have ex : ∃ i g, Impact F 7 j i g ∧ block i ≠ r := by
    apply Classical.byContradiction;intro n;exact b (fun i g h => Classical.byContradiction
      fun l => n ⟨i,g,h,l⟩)
  obtain ⟨i,g,h,d⟩ := ex
  have y := (k _ (affectedOf p h.1)).resolve_left d
  apply v.hand p q e a
  intro t z m
  have b1 := sites p q a h
  have b2 := sites p q a m
  have eq : ∀ i ∈ positions, ¬Portals.view i 7 → block i = i := by decide
  have e1 := eq i (List.mem_filter.mp (arrival.mp h.1).2.1).1 (q.dark (a:=(i,g)) p (by decide) h.1)
  have e2 := eq t (List.mem_filter.mp (arrival.mp m.1).2.1).1 (q.dark (a:=(t,z)) p (by decide) m.1)
  have z1 := k _ (affectedOf p m.1)
  unfold collision at w
  omega

theorem byPorts (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s) (u : Port F r U) (v : Port F s V) :
    88 + savings F ρ ≤ F.length + Ripple.changed ρ + (if collision r s then damages ρ 4 else 0) := by
  let B := fun i => damages ρ i + if collision r s ∧ i = 4 then damages ρ i else 0
  have z (i) (a : i ∈ positions) : Patch F ρ i (B i) := by
    unfold B;split
    · exact doublePatch p q e k u v a
    next w =>
      have H := simplePatch p q e k u v a w
      have L (x) (m : x ∈ wrong ρ i) :
          Harbor.diff ρ x ∈ ([] : List Gate).map val ++ stockFor F ρ i :=
        onShelf _ _ _ (List.mem_cons.mp (H _ (List.mem_filter.mp m).1))
      simpa using byKeys (G:=[]) (fun _ t => haveOutput p ρ a t) True.intro L
  have y := e.price p z
  have j : (positions.map B).sum = Ripple.changed ρ + (if collision r s then damages ρ 4 else 0) := by
    unfold Ripple.changed
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    by_cases h : collision r s <;> simp [B,h] <;> omega
  rw [j] at y;omega
end SpanX

end
end MC.Cut.Strip.Fold
