import ArchLimits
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
def Seen (F : List Gate) (T : Mask) (j i : Nat) (g : Gate) :=
  (i,g) ∈ arrivals F (block i) ∧ usedAt F j (val g) ∧ seeAt j T ≠ 0

theorem readLost (q : Global F 7 T) (m : g ∈ F) (n : val g ∉ stage F)
    (arm : x = g.1 ∨ x = g.2) (o : omitArm F g x) :
    x = T ∧ ∃ i, (i,g) ∈ arrivals F (block i) := by
  obtain ⟨i,d,y,h⟩ := originArm q.good m n arm o
  have e := q.imports _ _ d
  have c := singleRaw q.good d (by rw [e];exact q.st)
  change Flow.incoming F i g = T at e
  unfold Flow.incoming at e
  change (rawIn F i g.1 = 0 ∧ rawIn F i g.2 = g.2) ∨
    (rawIn F i g.2 = 0 ∧ rawIn F i g.1 = g.1) at c
  exact ⟨by rcases arm with rfl|rfl <;> bv_decide,i,d⟩

theorem lostEffect (q : Global F 7 T) (s : j ∈ positions) (m : g ∈ F) (n : val g ∉ stage F)
    (u : usedAt F j (val g)) (arm : x = g.1 ∨ x = g.2) :
    EitherZero T (seeAt j (lost F g x)) ∧
    (seeAt j (lost F g x) ≠ 0 → ∃ i, Seen F T j i g) := by
  unfold Harbor.lost
  split
  next h =>
    obtain ⟨rfl,i,v⟩ := readLost q m n arm h
    exact ⟨by rw [viewLaw s q.pos q.lane];split <;> simp [EitherZero],fun w => ⟨i,v,u,w⟩⟩
  simp [EitherZero,seeAt]

theorem damageLine (q : Global F 7 T) (e : Edit F ρ) :
    88 + savings F ρ ≤ F.length + Ripple.changed ρ := by
  apply e.price q.good (B:=damages ρ)
  intro j s
  have k (x) (m : x ∈ wrong ρ j) : Harbor.diff ρ x ∈ ([] : List Gate).map val ++ stockFor F ρ j := by
    have z := e.outputSpan q.good s (D:=EitherZero T) ⟨.inl rfl,fun h k => xorClosed h k⟩
      (by
        intro g h v u
        have a := (lostEffect q s h v u (x:=g.1) (.inl rfl)).1
        have b := (lostEffect q s h v u (x:=g.2) (.inr rfl)).1
        have := xorClosed a b
        unfold Harbor.leak
        unfold EitherZero seeAt at this ⊢;bv_decide) (List.mem_filter.mp m).1
    rcases z with z|z
    · exact onShelf F ρ j (.inl z)
    exact onShelf F ρ j (.inr (z.symm ▸ q.st))
  simpa using (byKeys (G:=[]) (fun _ m => haveOutput q.good ρ s m) True.intro k)

theorem sourceOf (q : Global F 7 T) (e : Edit F ρ) (s : j ∈ positions)
    (w : damages ρ j ≠ 0) : ∃ i g, Seen F T j i g := by
  apply Classical.byContradiction;intro o
  have z : wrong ρ j = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    have y := e.outputSpan q.good s (D:=fun y => y=0) ⟨rfl,by rintro _ _ rfl rfl;simp⟩ (by
      intro g m n a
      have one (x) (arm : x = g.1 ∨ x = g.2) : seeAt j (lost F g x) = 0 := by
        apply Classical.byContradiction;intro h
        obtain ⟨i,d⟩ := (lostEffect q s m n a arm).2 h
        exact o ⟨i,g,d⟩
      have A := one _ (.inl rfl);have B := one _ (.inr rfl)
      unfold Harbor.leak;unfold seeAt at A B ⊢;bv_decide) u
    change Harbor.diff ρ x = 0 at y
    unfold Harbor.diff at y
    exact bne_iff_ne.mp v (by bv_decide)
  exact w (by simp [damages,z])
end Bridge

end
end MC.Cut.Strip.Fold
