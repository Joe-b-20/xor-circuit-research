import ReplayPair
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical
variable {A : Mask}

/-- Suppress the same interior occurrences after changing the image
of one outside bit. Endpoints are evaluated in the new coordinates. -/
def shifted (F H : List Gate) (t : Nat) (A : Mask) (i : Nat) (x : Mask) :=
  if hidden F x (seeAt i x) ∧ Flow.shift t A i x ∉ (0:Mask)::stage H then 0
  else Flow.shift t A i x

theorem zeroOrFree (u : omitted (hidden F) i g) :
    shifted F H t A i (val g) ∈ (0:Mask)::stage H := by
  rw [shifted];split
  · exact List.mem_cons_self
  next n => exact Classical.byContradiction fun y => n ⟨u,y⟩

def Bridges (F H : List Gate) (T A : Mask) :=
  ∀ x ∈ limits F T, x ^^^ A ∈ (0:Mask)::stage H

theorem linkRead (q : Exact F T r) (w : T.getLsbD t) (d : Bridges F H T A)
    (m : g ∈ F) (u : i ∈ usesAt F g) (n : ¬omitted (hidden F) i g)
    (l : x = g.1 ∨ x = g.2) : shifted F H t A i x = Flow.shift t A i x := by
  rw [shifted]
  apply if_neg
  rintro ⟨⟨c,h,b,rfl⟩,bad⟩
  have s := (List.mem_filter.mp u).1
  obtain ⟨y,z⟩ := q.valid.closed _ m _ s (used u)
  have e : usedAt F i (val h) := by rcases l with a|a <;> rw [a] <;> assumption
  apply bad
  rw [Flow.shift,hiddenPart q s e b c,if_pos w]
  exact d _ (lastRead q m u n b l c)

theorem shiftPlan (q : Exact F T r) (w : T.getLsbD t)
    (a : A ∈ (0:Mask)::stage F) (v : Safe F whole t A)
    (l : stage F ⊆ stage H) (d : Bridges F H T A) :
    WithBase F H whole (shifted F H t A) := by
  have c := shiftLegal q.valid a v
  refine ⟨?_,?_,?_,?_⟩
  · intro i s _ x m
    rw [shifted];split
    · exact List.mem_cons_self
    exact List.mem_cons.mpr ((List.mem_cons.mp (c.start _ s trivial x m)).imp_right fun y => l y)
  · intro i s _ x m
    have y := Lens.dest s m
    have k : ¬hidden F x (seeAt i x) := fun z => z.1 y
    rw [shifted,if_neg (fun z => k z.1)]
    exact c.finish i s trivial x m
  · intro i s _ o x m b n
    obtain ⟨e,h⟩ := c.handoff _ s trivial o x m b n
    have eq := ((Flow.ordinary q.valid whole).handoff _ s trivial o x m b n).1
    simp only [shifted,← e,← eq]
    split <;> simp [h]
  intro g m i u _ nz ns _
  have k : ¬omitted (hidden F) i g := fun y =>
    (List.mem_cons.mp (zeroOrFree (H:=H) (t:=t) (A:=A) y)).elim nz ns
  rw [linkRead q w d m u k (.inl rfl),linkRead q w d m u k (.inr rfl),
    shifted,if_neg (fun y => k y.1)]
  exact shiftXor _ _ _ _

theorem shiftBound (q : Exact F T r) (w : T.getLsbD t)
    (a : A ∈ (0:Mask)::stage F) (v : Safe F whole t A)
    (j : wellFormed H) (b : Fresh H) (l : stage F ⊆ stage H) (d : Bridges F H T A)
    (n : kept H ≤ kept F + i) :
    88 + Routes.absent F ≤ F.length + i := by
  have o := shiftPlan q w a v l d
  have h := chargedCost q.valid j b o
  have k : lossCount F (hidden F) ≤ Lens.saving F (tax F H (shifted F H t A)) := by
    apply subLen ((slotsDistinct q.valid).filter _)
    intro x m
    obtain ⟨s,y⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨s,?_⟩
    rcases List.mem_cons.mp (zeroOrFree (H:=H) (t:=t) (A:=A)
      (of_decide_eq_true y)) with z|z <;> simp [tax,z]
  have := allRepeats q
  have := Routes.balance F
  omega

/-- The two receiving stripes are the only forbidden positions for
an offset that is safe independently of the actual handoffs. -/
def Clear (A : Mask) := A &&& stripe 1 = 0 ∧ A &&& stripe 4 = 0
instance (A : Mask) : Decidable (Clear A) := by unfold Clear;infer_instance

theorem isSafe (e : Clear A) : Safe F whole t A := by
  intro i _ _ h _ _ _ _ _
  have y : i = 1 ∨ i = 4 := by simpa [dropHigh] using h
  rcases y with rfl|rfl
  · exact e.1
  exact e.2

theorem freeShift (q : Exact F T r) (w : T.getLsbD t)
    (a : A ∈ (0:Mask)::stage F) (v : Safe F whole t A)
    (d : Bridges F F T A) : 88 + Routes.absent F ≤ F.length := by
  exact shiftBound (i:=0) q w a v q.valid.ok.1 q.valid.fr (List.Subset.refl _) d (by omega)

end
end MC.Cut.Strip.Replay
