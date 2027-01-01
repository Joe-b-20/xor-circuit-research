import ReplayOffset
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical
variable {A : Mask} {s l : Nat}

def SeparatedRoots (F : List Gate) (t : Nat) :=
  ∀ i g, Lens.entry F t i g → omitted (hidden F) i g

/-- Two distinct terminal shared gates use up both possible starting
points. Every entry is then on a discarded view. -/
theorem guarded (q : Exact F T r) (c : Channel F whole T i h j k)
    (l : TreeLaw F T h k) (n : 2 ≤ (limits F T).length) (w : T.getLsbD t) :
    SeparatedRoots F t := by
  have sub : Flow.starts F ⊆ [h,k] := by
    intro g d
    obtain ⟨b,a⟩ := List.mem_filter.mp d
    obtain ⟨u,v⟩ := sharedMem.mp b
    rcases (l g u v).2.2 with y|⟨z,m,e,f,_⟩
    · simpa using y.1
    exact (of_decide_eq_true a ⟨z,m,e,f⟩).elim
  have both : h ∈ Flow.starts F ∧ k ∈ Flow.starts F := by
    have a := endCount q
    rw [limits,List.length_map] at n
    have nd : (Flow.starts F).Nodup := ((gatesND q.valid.fr).filter _).filter _
    constructor
    · apply Classical.byContradiction;intro b
      have u : Flow.starts F ⊆ [k] := fun _ e => (List.mem_cons.mp (sub e)).resolve_left
        fun eq => b (eq ▸ e)
      have d := subLen nd u;rw [List.length_singleton] at d;omega
    apply Classical.byContradiction;intro b
    have u : Flow.starts F ⊆ [h] := by
      intro x m
      exact List.mem_singleton.mpr ((List.mem_cons.mp (sub m)).resolve_right
        fun y => b ((List.mem_singleton.mp y) ▸ m))
    have d := subLen nd u;rw [List.length_singleton] at d;omega
  intro u g e
  have z : g ∈ Routes.shared F := by
    rcases c.ports.only u g trivial e.1 e.2.1 (lostEntry q.valid e) with a|a
    · rw [(Prod.mk.inj a).2];exact (List.mem_filter.mp both.1).1
    rw [(Prod.mk.inj a).2];exact (List.mem_filter.mp both.2).1
  have y := occupied q w e.1 (sharedMem.mp z).2
  exact ⟨fun d => Trail.visible d y e.2.2.1,g,z,rfl⟩

/-- The offset need never occur as an actual wire. It is used to
choose the masks of the replay, and stage values keep their projection. -/
def internalShift (F H : List Gate) (t : Nat) (A : Mask) (i : Nat) (x : Mask) :=
  if x ∈ stage F then seeAt i x else shifted F H t A i x

theorem internalFree (u : i ∈ usesAt F g) (z : omitted (hidden F) i g) :
    internalShift F H t A i (val g) ∈ (0:Mask)::stage H := by
  rw [internalShift,if_neg (Lens.nonstage u)]
  exact zeroOrFree z

theorem internalPlan (q : Exact F T r) (w : T.getLsbD t)
    (b : SeparatedRoots F t) (v : Safe F whole t A)
    (l : stage F ⊆ stage H) (d : Bridges F H T A) :
    WithBase F H whole (internalShift F H t A) := by
  have c := Flow.ordinary q.valid whole
  refine ⟨?_,?_,?_,?_⟩
  · intro i s _ x m
    rw [internalShift,if_pos m]
    exact List.mem_cons.mpr ((List.mem_cons.mp (c.start _ s trivial x m)).imp_right fun y => l y)
  · intro i s _ x m
    have y := Lens.dest s m
    simp [internalShift,shifted,hidden,Flow.shift,Flow.rest,y]
  · intro i s _ o x m a n
    obtain ⟨e,f⟩ := c.handoff i s trivial o x m a n
    have eq : Flow.shift t A i x = Flow.shift t A (i-1) x := by simp only [Flow.shift,Flow.rest,e]
    have y : Flow.shift t A i x &&& stripe i = 0 := by
      rw [Flow.shift];split
      next h => have := v _ s trivial o _ m a n h;bv_decide
      simpa using f
    simp only [internalShift,if_neg n,shifted,← eq,← e]
    split <;> simp [y]
  intro g m i u _ nz ns _
  have k : ¬omitted (hidden F) i g := fun y =>
    (List.mem_cons.mp (internalFree (H:=H) (t:=t) (A:=A) u y)).elim nz ns
  have z (x) (p : x = g.1 ∨ x = g.2) :
      internalShift F H t A i x = Flow.shift t A i x := by
    rw [internalShift];split
    next a =>
      have h : ¬(Flow.rest i x).getLsbD t := by
        intro r1
        obtain ⟨e,r2⟩ := restBit.mp r1
        apply k;apply b
        refine ⟨m,u,e,?_⟩
        rcases p with rfl|rfl
        · exact .inl ⟨a,r2⟩
        exact .inr ⟨a,r2⟩
      rw [Flow.shift,if_neg h];simp
    exact linkRead q w d m u k p
  rw [z g.1 (.inl rfl),z g.2 (.inr rfl),internalShift,if_neg (Lens.nonstage u),
    shifted,if_neg (fun y => k y.1)]
  exact shiftXor _ _ _ _

theorem internalPrice (q : Exact F T r) (w : T.getLsbD t)
    (a : SeparatedRoots F t) (v : Safe F whole t A)
    (j : wellFormed H) (b : Fresh H) (l : stage F ⊆ stage H) (d : Bridges F H T A)
    (n : kept H ≤ kept F + i) :
    88 + Routes.absent F ≤ F.length + i := by
  have o := internalPlan q w a v l d
  have h := chargedCost q.valid j b o
  have k : lossCount F (hidden F) ≤ Lens.saving F (tax F H (internalShift F H t A)) := by
    apply subLen ((slotsDistinct q.valid).filter _)
    intro x m
    obtain ⟨s,y⟩ := List.mem_filter.mp m
    refine List.mem_filter.mpr ⟨s,?_⟩
    rcases List.mem_cons.mp (internalFree (H:=H) (t:=t) (A:=A)
      (spotMem s).2 (of_decide_eq_true y)) with z|z <;> simp [tax,z]
  have := allRepeats q
  have := Routes.balance F
  omega

end
end MC.Cut.Strip.Replay
