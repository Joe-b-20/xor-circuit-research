import FoldBands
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
variable {w : Nat} {X Y : Mask}
def route (r t s w j : Nat) := Portals.view j t && positions.any fun i =>
  block i == r && !Portals.view i t && (Lens.window i &&& Lens.window j != 0 ||
    (block j == s && Portals.view i w && !Portals.view j w))
def covers (r t s w j : Nat) := route r t s w j || route s w r t j
def capacity (r t s w : Nat) :=
  (positions.map (fun j => if covers r t s w j then 4 else 0)).sum

open Classical
theorem Band.routeOf (b : Band F r t X) (c : Band F s w Y) (p : Valid F)
    (k : ∀ h ∈ affected F, h = r ∨ h = s)
    (a : (i,g) ∈ arrivals F r) (d : j ∈ positions) (u : usedAt F j (val g))
    (v : seeAt j X ≠ 0) : route r t s w j := by
  obtain ⟨m,z,h,_⟩ := arrival.mp a
  have y : i ∈ positions := (List.mem_filter.mp z).1
  have f : Portals.view j t := by
    apply Classical.byContradiction;intro l
    exact v ((viewLaw d b.pos b.lane).trans (if_neg l))
  refine Bool.and_eq_true_iff.mpr ⟨f,List.any_eq_true.mpr ⟨i,y,Bool.and_eq_true_iff.mpr
    ⟨by simp [show block i = r from h,b.hide p a],?_⟩⟩⟩
  by_cases o : Lens.window i &&& Lens.window j = 0
  case neg => exact Bool.or_eq_true_iff.mpr (.inl (bne_iff_ne.mpr o))
  have l := b.visible p a
  have n : val g ∉ stage F := nonstage z
  have x : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have t1 : Flow.rest j (val g) ≠ 0 := by
    intro e;apply l;unfold Flow.rest seeAt at e;unfold seeAt;bv_decide
  have e : block j = s := by
    apply Classical.byContradiction;intro e
    have h3 : EitherZero X (Flow.rest j (val g)) := by
      apply Portals.span p (r:=block j) (D:=EitherZero X) ⟨.inl rfl,fun h k => xorClosed h k⟩
        _ _ d rfl _ x u n
      intro a l
      have y := (k _ (affectedOf p l)).resolve_right e
      rw [y] at l;exact .inr (b.imports _ l)
    apply v;rw [←h3.resolve_left t1];unfold Flow.rest seeAt;bv_decide
  have h1 : Flow.rest j (val g) = Y := (c.part p d e x n u).resolve_left t1
  have hx : seeAt i Y ≠ 0 := by
    intro e;apply l;unfold Flow.rest seeAt at h1;unfold seeAt at e ⊢;bv_decide
  have yi : Portals.view i w := by
    apply Classical.byContradiction;intro l
    exact hx ((viewLaw y c.pos c.lane).trans (if_neg l))
  have yj : ¬Portals.view j w := by
    intro a
    have l := (viewLaw d c.pos c.lane).trans (if_pos a)
    apply c.ne;unfold Flow.rest seeAt at h1;unfold seeAt at l;bv_decide
  simp [e,yi,yj]

theorem originBand (b : Band F r t X) (p : Valid F)
    (a : (i,g) ∈ arrivals F r) (h : x = g.1 ∨ x = g.2)
    (e : rawIn F i x = x) (n : x ≠ 0) : x = X := by
  have u := b.arm p a
  rcases h with rfl|rfl <;> bv_decide

theorem leakOrigin (b : Band F r t X) (c : Band F s w Y) (p : Valid F)
    (k : ∀ h ∈ affected F, h = r ∨ h = s) (m : g ∈ F) (n : val g ∉ stage F)
    (d : j ∈ positions) (u : usedAt F j (val g)) (h : x = g.1 ∨ x = g.2) :
    plane X Y (lost F g x) ∧ (¬covers r t s w j → seeAt j (lost F g x) = 0) := by
  unfold Harbor.lost;split
  · rename_i o
    obtain ⟨i,a,y,z⟩ := originArm p m n h o
    rcases k _ (affectedOf p a) with e|e
    · rw [e] at a
      rw [originBand b p a h y z]
      refine ⟨.inr (.inl rfl),fun q => Classical.byContradiction fun v => q ?_⟩
      exact Bool.or_eq_true_iff.mpr (.inl (b.routeOf c p k a d u v))
    rw [e] at a
    rw [originBand c p a h y z]
    refine ⟨.inr (.inr (.inl rfl)),fun q => Classical.byContradiction fun v => q ?_⟩
    exact Bool.or_eq_true_iff.mpr (.inr (c.routeOf b p (fun _ l => (k _ l).symm) a d u v))
  exact ⟨.inl rfl,fun _ => by simp [seeAt]⟩

end
end MC.Cut.Strip.Fold
