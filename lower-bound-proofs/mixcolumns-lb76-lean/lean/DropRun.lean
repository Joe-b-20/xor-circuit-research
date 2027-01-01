import TriConnect
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- A local request need only be paid once, even when two groups in a block use it.
For a value used across blocks, each requesting group sees the same global value. -/
structure Rules (F : List Gate) (ρ : Mask → Mask) (A : Nat → Mask → Prop)
    (V : Nat → Mask → Mask) (D : Gate → Bool) : Prop where
  ok : Valid F
  add : ∀ i x y, V i (x ^^^ y) = V i x ^^^ V i y
  inside : ∀ i ∈ positions, ∀ x, seeAt i (V i x) = V i x
  use : ∀ {i x}, A i x → i ∈ positions ∧ usedAt F i x
  pair : ∀ {x i j}, A i x → A j x → block i ≠ block j → V i x = ρ x
  together : ∀ {g i j}, g ∈ F → A i (val g) → A j (val g) → block i ≠ block j →
    (¬A i g.1 ∧ ¬A i g.2) ∨ (¬A j g.1 ∧ ¬A j g.2) ∨
    (∀ x, x = g.1 ∨ x = g.2 → (A i x ∧ A j x) ∨ V i x = 0)
  same : ∀ {x i j}, x ∈ wires F → x ∉ stage F → A i x → A j x → block i = block j → V i x = V j x
  free : ∀ {g}, g ∈ F → D g → val g ∉ stage F ∧
    ∀ i, A i (val g) → V i g.1 = 0 ∨ V i g.2 = 0 ∨ V i (val g) = 0

structure Supply (F : List Gate) (ρ : Mask → Mask) (A : Nat → Mask → Prop)
    (V : Nat → Mask → Mask) (P : Bundle.Plan) : Prop where
  global : Images F P ρ
  stageAt : ∀ x ∈ stage F, ∀ i ∈ positions, V i x ∈ top P
  off : ∀ g ∈ F, val g ∉ stage F → ∀ i, A i (val g) →
    ∀ x, x = g.1 ∨ x = g.2 → x ∉ stage F → ¬ A i x → V i x ∈ top P

structure InHand (F : List Gate) (ρ : Mask → Mask) (A : Nat → Mask → Prop)
    (V : Nat → Mask → Mask) (P : Bundle.Plan) (x : Mask) : Prop where
  get : ∀ i, A i x → V i x ∈ Bundle.stock P i
  joint : ∀ i j, A i x → A j x → block i ≠ block j → ρ x ∈ top P

theorem Supply.grow (s : Supply F ρ A V P) (l : top P ⊆ top Q) : Supply F ρ A V Q :=
  ⟨fun _ h => l (s.global _ h),fun _ m _ a => l (s.stageAt _ m _ a),
    fun _ m n _ a _ e u d => l (s.off _ m n _ a _ e u d)⟩

theorem InHand.grow (h : InHand F ρ A V P x) (l : Extends P Q) : InHand F ρ A V Q x :=
  ⟨fun _ a => l.store _ (h.get _ a),fun _ _ a b n => l.base (h.joint _ _ a b n)⟩

theorem Supply.base (s : Supply F ρ A V P) (q : Rules F ρ A V D) (m : x ∈ stage F) :
    InHand F ρ A V P x :=
  ⟨fun _ h => here _ _ (s.stageAt _ m _ (q.use h).1),fun _ _ _ _ _ => s.global _ m⟩

theorem first (q : Rules F ρ A V D) (m : ∃ i, A i x)
    (same : ∀ i j, A i x → A j x → block i = block j) :
    ∃ i, A i x ∧ ∀ j, A j x → i = j ∨ dropHigh j ∧ i = j-1 := by
  obtain ⟨i,u⟩ := m
  by_cases a : dropHigh i ∧ A (i-1) x
  · obtain ⟨n,v⟩ := prevPlain a.1
    refine ⟨i-1,a.2,?_⟩
    intro j w
    by_cases e : i-1 = j
    · exact .inl e
    exact .inr ((sameBlock v (q.use w).1 e (same _ _ a.2 w)).resolve_right fun h => n h.1)
  refine ⟨i,u,?_⟩
  intro j w
  by_cases e : i = j
  · exact .inl e
  exact .inr ((sameBlock (q.use u).1 (q.use w).1 e (same _ _ u w)).resolve_right
    fun h => a ⟨h.1,h.2 ▸ w⟩)


theorem jointStep (q : Rules F ρ A V D) (s : Supply F ρ A V P)
    (m : g ∈ F) (n : val g ∉ stage F) (a : A i (val g)) (b : A j (val g)) (e : block i ≠ block j)
    (l : InHand F ρ A V P g.1) (h : InHand F ρ A V P g.2) :
    (V i g.1 ∈ top P ∧ V i g.2 ∈ top P) ∨ (V j g.1 ∈ top P ∧ V j g.2 ∈ top P) := by
  have opt (r) (u : A r (val g)) (x : Mask) (v : x = g.1 ∨ x = g.2)
      (f : ¬A r x) : V r x ∈ top P := by
    by_cases k : x ∈ stage F
    · exact s.stageAt _ k _ (q.use u).1
    exact s.off _ m n _ u _ v k f
  rcases q.together m a b e with z|z|z
  · exact .inl ⟨opt _ a _ (.inl rfl) z.1,opt _ a _ (.inr rfl) z.2⟩
  · exact .inr ⟨opt _ b _ (.inl rfl) z.1,opt _ b _ (.inr rfl) z.2⟩
  have both (x) (v : x = g.1 ∨ x = g.2) (w : InHand F ρ A V P x) : V i x ∈ top P := by
    rcases z _ v with ⟨r,t⟩|f
    · rw [q.pair r t e];exact w.joint _ _ r t e
    rw [f];exact List.mem_cons_self
  exact .inl ⟨both _ (.inl rfl) l,both _ (.inr rfl) h⟩
end
end MC.Cut.Strip.Fold.Triad.Drop
