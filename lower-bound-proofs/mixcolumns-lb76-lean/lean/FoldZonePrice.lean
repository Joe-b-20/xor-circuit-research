import FoldZone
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
open Classical

theorem zonePrice (b : Band F r t X) (c : Band F s w Y) (p : Valid F)
    (k : ∀ h ∈ affected F, h = r ∨ h = s) (e : Edit F ρ) :
    88 + savings F ρ ≤ F.length + Ripple.changed ρ + 1 ∧
    Ripple.changed ρ ≤ capacity r t s w := by
  have L (j) (d : j ∈ positions) (g) (m : g ∈ F) (n : val g ∉ stage F)
      (u : usedAt F j (val g)) : plane X Y (seeAt j (leak F g)) ∧
      (¬covers r t s w j → seeAt j (leak F g) = 0) := by
    obtain ⟨a,l⟩ := leakOrigin (x:=g.1) b c p k m n d u (.inl rfl)
    obtain ⟨z,y⟩ := leakOrigin (x:=g.2) b c p k m n d u (.inr rfl)
    refine ⟨Ripple.planeProjection p d b.st c.st ((planeSpace X Y).add a z),?_⟩
    intro h
    have A := l h;have B := y h;unfold leak;unfold seeAt at A B ⊢;bv_decide
  have R (i) (d : i ∈ positions) (x) (m : x ∈ primary (col i)) : plane X Y (diff ρ x) :=
    e.outputSpan p d (planeSpace _ _) (fun _ h n u => (L i d _ h n u).1) m
  constructor
  · by_cases z : singleLane (X ^^^ Y)
    case neg => exact Ripple.damagePrice p e b.st c.st z R
    obtain ⟨P,u,a,v⟩ := e.allocation p
    obtain ⟨Q,h,l,w,y⟩ := u.extendBase (List.mem_cons_of_mem _ (u.cover b.st))
        (List.mem_cons_of_mem _ (u.cover c.st)) z
    have f (i) (d : i ∈ positions) : Makes (Bundle.stock Q i) i (damages ρ i) := by
      have supply := (u.stock a i d).trans (l.store _)
      have out (x) (m : x ∈ primary (col i)) := supply (haveOutput p ρ d m)
      have keys (x) (m : x ∈ wrong ρ i) : diff ρ x ∈ Bundle.stock Q i := by
        apply Harbor.here Q i
        rcases R _ d _ (List.mem_filter.mp m).1 with k|k|k|k <;> rw [k]
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (h.cover b.st)
        · exact List.mem_cons_of_mem _ (h.cover c.st)
        exact w
      simpa using (byKeys (G:=[]) out True.intro keys)
    have k1 := h.finishOn (S:=Bundle.stock Q) (B:=damages ρ) (fun _ _ => List.Subset.refl _) f
    unfold Ripple.changed;omega
  apply sumBound;intro j d;split
  · exact wrongSize ρ d
  next n =>
    have y : wrong ρ j = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x v
      obtain ⟨m,h⟩ := List.mem_filter.mp v
      have A := e.outputSpan p d (D:=fun y => y=0) ⟨rfl,by rintro _ _ rfl rfl;simp⟩
        (fun _ t z u => (L j d _ t z u).2 n) m
      change diff ρ x = 0 at A;unfold Harbor.diff at A
      exact bne_iff_ne.mp h (by bv_decide)
    simp [damages,y]

theorem needFour (b : Band F r t X) (c : Band F s w Y) (p : Valid F)
    (k : ∀ h ∈ affected F, h = r ∨ h = s) (n : X ≠ Y) (z : F.length ≤ 77) :
    13 ≤ capacity r t s w ∧ ∀ ρ, Edit F ρ → 3 ≤ savings F ρ ∧
      87 + savings F ρ ≤ F.length + Ripple.changed ρ ∧
      13 ≤ Ripple.changed ρ ∧ Ripple.changed ρ ≤ capacity r t s w := by
  have f (ρ) (e : Edit F ρ) := zonePrice b c p k e
  obtain ⟨ρ,e⟩ := editExists p
  have a := f ρ e;have := saveThree p e b c n
  refine ⟨by omega,?_⟩
  intro τ h
  have d := f τ h;have := saveThree p h b c n;omega

end
end MC.Cut.Strip.Fold
