import SourceSpan
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
open MC.Innovations (sums)
variable {W : Word}

private theorem plusCoset {V : Mask → Prop}
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b))
    (x u v : Mask) (l : V u ∨ V (u ^^^ x)) (r : V v ∨ V (v ^^^ x)) :
    V (u ^^^ v) ∨ V (u ^^^ v ^^^ x) := by
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (plus l r)
  · right;rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide];exact plus l r
  · right;rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide];exact plus l r
  left;rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide];exact plus l r

/-- Extend a subspace to cover the requested values by two cosets, always
    keeping the translating vector outside the extended subspace. -/
private theorem splitSpan {V : Mask → Prop} (L : Word) (z : V 0)
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b)) (bad : ¬V x) :
    ∃ D : Mask → Prop, (∀ y, V y → D y) ∧ (∀ {a b}, D a → D b → D (a ^^^ b)) ∧
      ¬D x ∧ ∀ y ∈ L, D y ∨ D (y ^^^ x) := by
  induction L generalizing V with
  | nil => exact ⟨V,fun _ h => h,fun h t => plus h t,bad,by simp⟩
  | cons a L ih =>
    by_cases e : V (a ^^^ x)
    · obtain ⟨D,inc,p,n,v⟩ := ih z (fun h t => plus h t) bad
      refine ⟨D,inc,fun h t => p h t,n,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|k
      · exact .inr (inc _ e)
      exact v _ k
    let H := fun y : Mask => V y ∨ V (y ^^^ a)
    have k : ¬H x := by
      intro t
      exact e (by rw [BitVec.xor_comm];exact t.resolve_left bad)
    obtain ⟨D,inc,p,n,v⟩ := ih (V:=H) (.inl z) (fun h t => plusCoset (fun d u => plus d u) a _ _ h t) k
    refine ⟨D,fun _ h => inc _ (.inl h),fun h t => p h t,n,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|u
    · exact .inl (inc _ (.inr (by simpa using z)))
    exact v _ u

/-- If a direction x can be killed while preserving all targets, that
    substitution must be blocked by some actual source y whose image
    y XOR x would have to be newly computed. -/
theorem obstructClosed {V : Mask → Prop} (z : V 0)
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b)) (p : Minimum F)
    (others : ∀ y, port F B y → y ^^^ x ∉ free F B → V y)
    (goals : ∀ y, target B y → V y)
    (must : ∀ f : Mask → Mask, (∀ y, port F B y → f y ∈ free F B) →
      (∀ y, target B y → f y = y) →
      (∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2) →
      (∀ y, V y → f y = y) → (∀ y, V y → f (x ^^^ y) = y) → f x ≠ 0) : V x := by
  apply Classical.byContradiction;intro n
  obtain ⟨H,inc,closed,bad,cover⟩ := splitSpan (free F B) z (fun u v => plus u v) n
  let D := fun y : Mask => H y ∨ H (y ^^^ x)
  let f := fun y : Mask => if H y then y else y ^^^ x
  have src (y) (v : port F B y) : D y := cover _ v.1
  have step (u v) (l : D u) (r : D v) : D (u ^^^ v) :=
    plusCoset (fun d t => closed d t) x u v l r
  have send (y) (m : H (y ^^^ x)) : f y = y ^^^ x := by
    apply if_neg
    intro d
    apply bad
    have q := closed d m
    rwa [show y ^^^ (y ^^^ x) = x by bv_decide] at q
  have add (u v) (l : D u) (r : D v) : f (u ^^^ v) = f u ^^^ f v := by
    have fix (i) (z : H i) : f i = i := if_pos z
    rcases l with l|l <;> rcases r with r|r
    · rw [fix _ l,fix _ r,fix _ (closed l r)]
    · rw [fix _ l,send _ r,send _ (by rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide]
                                      exact closed l r)];bv_decide
    · rw [send _ l,fix _ r,send _ (by rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide]
                                      exact closed l r)];bv_decide
    rw [send _ l,send _ r,fix _ (by rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide]
                                    exact closed l r)];bv_decide
  have on (y) (v : port F B y) : f y ∈ free F B := by
    by_cases q : H y
    · rw [show f y = y from if_pos q];exact v.1
    rw [show f y = y ^^^ x from if_neg q]
    exact Classical.byContradiction (fun b => q (inc _ (others _ v b)))
  have h := propagate p B src step
  have fixe (y) (a : V y) : f y = y := if_pos (inc y a)
  exact must f on (fun y m => fixe _ (goals _ m)) (fun g m => add _ _ (h g m).1 (h g m).2)
    fixe (by
      intro y hy
      have q : H (x ^^^ y ^^^ x) := by
        rw [show x ^^^ y ^^^ x = y by bv_decide]
        exact inc _ hy
      rw [send _ q];bv_decide) (by simp [f,bad])

theorem obstructSpan (p : Minimum F) (a : port F B x)
    (others : ∀ y, port F B y → y ^^^ x ∉ free F B → y ∈ sums W)
    (goals : ∀ y, target B y → y ∈ sums W) : x ∈ sums W := by
  apply obstructClosed (Innovations.zero W) (fun u v => Innovations.add u v) p others goals
  exact fun f on fix lin _ _ => survive p B f on fix lin a
/-- A gate answer cannot become a free target y. This remains true for
    arbitrary y, including zero. -/
theorem displacementSpan (p : Minimum F) (m : g ∈ remnant F B)
    (freeY : y ∈ free F B) (fixed : y ∈ sums W)
    (others : ∀ z, port F B z → z ^^^ (val g ^^^ y) ∉ free F B → z ∈ sums W)
    (goals : ∀ z, target B z → z ∈ sums W) : val g ∈ sums W := by
  have h : val g ^^^ y ∈ sums W := by
    apply obstructClosed (Innovations.zero W) (fun u v => Innovations.add u v) p others goals
    intro f on fix lin _ drop _
    have e := drop _ fixed
    rw [show val g ^^^ y ^^^ y = val g by bv_decide] at e
    exact (rigid p B f on fix lin g m).2.2 (e.symm ▸ freeY)
  have t := Innovations.add h fixed
  rwa [show val g ^^^ y ^^^ y = val g by bv_decide] at t

/-- The rank test for an actual operand includes internal wires, even
    if they did not enter the cut from the free pool. -/
theorem operandSpan (p : Minimum F) (m : g ∈ remnant F B) (used : x = g.1 ∨ x = g.2)
    (others : ∀ y, port F B y → y ^^^ x ∉ free F B → y ∈ sums W)
    (goals : ∀ y, target B y → y ∈ sums W) : x ∈ sums W := by
  apply obstructClosed (Innovations.zero W) (fun u v => Innovations.add u v) p others goals
  intro f on fix lin _ _
  have h := rigid p B f on fix lin g m
  rcases used with rfl|rfl
  · exact h.1
  exact h.2.1

#print axioms displacementSpan
#print axioms operandSpan
#print axioms obstructSpan
end
end MC.Cut.Strip.Fold.Triad.Core
