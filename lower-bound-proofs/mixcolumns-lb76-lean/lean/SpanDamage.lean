import SpanGeometry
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
theorem origin (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (arm : x = g.1 ∨ x = g.2) (o : omitArm F g x) :
    Foreign F x ∧ ∃ i, (i,g) ∈ arrivals F (block i) := by
  obtain ⟨i,d,y,h⟩ := originArm p m n arm o
  refine ⟨⟨h,block i,(i,g),d,?_⟩,i,d⟩
  rcases arm with rfl|rfl
  · exact .inl y
  exact .inr y

theorem witness (p : Valid F) (q : Only F t) (l : t ∈ positions)
    (e : Edit F ρ) (s : j ∈ positions) (w : damages ρ j ≠ 0) : ∃ i g, Impact F t j i g := by
  apply Classical.byContradiction;intro o
  have z : wrong ρ j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    have y := e.outputSpan p s (D:=fun y => y=0) ⟨rfl,by rintro _ _ rfl rfl;simp⟩ (by
      intro g m n a
      have one (x) (arm : x = g.1 ∨ x = g.2) : seeAt j (lost F g x) = 0 := by
        unfold Harbor.lost
        split
        next h =>
          obtain ⟨b,i,d⟩ := origin p m n arm h
          rw [viewLaw s l (q _ b),if_neg (fun k => o ⟨i,g,d,a,k⟩)]
        simp [seeAt]
      have A := one _ (.inl rfl);have B := one _ (.inr rfl)
      unfold Harbor.leak;unfold seeAt at A B ⊢;bv_decide) u
    change Harbor.diff ρ x = 0 at y
    unfold Harbor.diff at y
    exact bne_iff_ne.mp v (by bv_decide)
  exact w (by simp [damages,z])

def Flat (F : List Gate) (X Y : Mask) := ∀ x, Foreign F x → plane X Y x

theorem Flat.loss (q : Flat F X Y) (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (arm : x = g.1 ∨ x = g.2) : plane X Y (lost F g x) := by
  unfold Harbor.lost
  split
  next h => exact q _ (origin p m n arm h).1
  exact .inl rfl

theorem Flat.errors (q : Flat F X Y) (p : Valid F) (e : Edit F ρ)
    (a : X ∈ stage F) (b : Y ∈ stage F) (s : i ∈ positions) (m : x ∈ primary (col i)) :
    plane X Y (Harbor.diff ρ x) :=
  e.outputSpan p s (planeSpace _ _) (fun _ h n _ =>
    Ripple.planeProjection p s a b ((planeSpace X Y).add
      (q.loss p h n (.inl rfl)) (q.loss p h n (.inr rfl)))) m

theorem Flat.bill (q : Flat F X Y) (p : Valid F) (e : Edit F ρ)
    (a : X ∈ stage F) (b : Y ∈ stage F) :
    88 + savings F ρ ≤ F.length + Ripple.changed ρ + 1 := by
  have R (i) (d : i ∈ positions) (x) (m : x ∈ primary (col i)) :
      plane X Y (Harbor.diff ρ x) := q.errors p e a b d m
  by_cases z : singleLane (X ^^^ Y)
  case neg => exact Ripple.damagePrice p e a b z R
  obtain ⟨P,u,v,c⟩ := e.allocation p
  obtain ⟨Q,h,l,w,y⟩ := u.extendBase (List.mem_cons_of_mem _ (u.cover a))
      (List.mem_cons_of_mem _ (u.cover b)) z
  have f (i) (d : i ∈ positions) : Makes (Bundle.stock Q i) i (damages ρ i) := by
    have supply := (u.stock v i d).trans (l.store _)
    have out (x) (m : x ∈ primary (col i)) := supply (haveOutput p ρ d m)
    have keys (x) (m : x ∈ wrong ρ i) : Harbor.diff ρ x ∈ Bundle.stock Q i := by
      apply Harbor.here Q i
      rcases R _ d _ (List.mem_filter.mp m).1 with k|k|k|k <;> rw [k]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.cover a)
      · exact List.mem_cons_of_mem _ (h.cover b)
      exact w
    simpa using (byKeys (G:=[]) out True.intro keys)
  have k1 := h.finishOn (S:=Bundle.stock Q) (B:=damages ρ) (fun _ _ => List.Subset.refl _) f
  unfold Ripple.changed;omega
end SpanX

end
end MC.Cut.Strip.Fold
