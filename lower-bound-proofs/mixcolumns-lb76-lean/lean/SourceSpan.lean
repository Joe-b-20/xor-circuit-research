import PortRigidity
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

/-- Reason about inputs actually used by remnant gates, excluding unused free wires. -/
theorem propagate {D : Mask → Prop} (p : Minimum F) (B : Nat → Bool)
    (src : ∀ x, port F B x → D x)
    (step : ∀ a b, D a → D b → D (a ^^^ b)) :
    ∀ g ∈ remnant F B, D g.1 ∧ D g.2 := by
  suffices ∀ R : List Gate, R ⊆ remnant F B → containsAll (free F B) R →
      ∀ g ∈ R, D g.1 ∧ D g.2 from
    this _ (List.Subset.refl _) (residualExact p B).1.1
  intro R
  induction R with
  | nil => simp
  | cons g G ih =>
    intro inc w h m
    obtain ⟨u,v,e⟩ := w
    obtain ⟨r,t⟩ := List.cons_subset.mp inc
    have j := ih t e
    rcases List.mem_cons.mp m with rfl|m
    · have use (x) (a : x ∈ G.map val ++ free F B) (z : x = h.1 ∨ x = h.2) : D x := by
        rcases List.mem_append.mp a with b|b
        · obtain ⟨g,m,rfl⟩ := List.mem_map.mp b
          exact step g.1 g.2 (j g m).1 (j g m).2
        exact src x ⟨b,h,r,z⟩
      exact ⟨use _ u (.inl rfl),use _ v (.inr rfl)⟩
    exact j h m

/-- No active source can be independent of all the other sources and selected targets. -/
theorem sourceClosed {V : Mask → Prop} (z : V 0)
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b)) (p : Minimum F) (a : port F B x)
    (others : ∀ y, port F B y → y ≠ x → V y)
    (goals : ∀ y, target B y → V y) : V x := by
  apply Classical.byContradiction
  intro bad
  let D := fun y : Mask => V y ∨ V (y ^^^ x)
  let f := fun y : Mask => if V y then y else y ^^^ x
  have zero : f x = 0 := by simp [f,bad]
  have src (y) (v : port F B y) : D y := by
    by_cases q : y = x
    · exact .inr (by rw [q,show x ^^^ x = 0 by bv_decide];exact z)
    exact .inl (others y v q)
  have step (u v) (l : D u) (r : D v) : D (u ^^^ v) := by
    rcases l with l|l <;> rcases r with r|r
    · exact .inl (plus l r)
    · right;rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide];exact plus l r
    · right;rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide];exact plus l r
    left;rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide];exact plus l r
  have send (y) (m : V (y ^^^ x)) : f y = y ^^^ x := by
    apply if_neg
    intro d
    apply bad
    have q := plus d m
    rwa [show y ^^^ (y ^^^ x) = x by bv_decide] at q
  have add (u v) (l : D u) (r : D v) : f (u ^^^ v) = f u ^^^ f v := by
    have fix (i) (z : V i) : f i = i := if_pos z
    rcases l with l|l <;> rcases r with r|r
    · rw [fix _ l,fix _ r,fix _ (plus l r)]
    · rw [fix _ l,send _ r,send _ (by rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide]
                                      exact plus l r)];bv_decide
    · rw [send _ l,fix _ r,send _ (by rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide]
                                      exact plus l r)];bv_decide
    rw [send _ l,send _ r,fix _ (by rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide]
                                    exact plus l r)];bv_decide
  have on (y) (v : port F B y) : f y ∈ free F B := by
    by_cases q : y = x
    · rw [q,zero];simp [free]
    rw [show f y = y from if_pos (others _ v q)];exact v.1
  have h := propagate p B src step
  exact survive p B f on (fun y m => if_pos (goals _ m))
    (fun g m => add _ _ (h g m).1 (h g m).2) a zero

theorem sourceSpan (p : Minimum F) (a : port F B x)
    (others : ∀ y, port F B y → y ≠ x → y ∈ sums W)
    (goals : ∀ y, target B y → y ∈ sums W) : x ∈ sums W := by
  exact sourceClosed (Innovations.zero W) (fun u v => Innovations.add u v) p a others goals
#print axioms sourceSpan
end
end MC.Cut.Strip.Fold.Triad.Core
