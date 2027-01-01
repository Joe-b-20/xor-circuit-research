import FlowMask
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

def EitherZero (T x : Mask) := x = 0 ∨ x = T

variable {T : Mask}

theorem xorClosed (a : EitherZero T x) (b : EitherZero T y) : EitherZero T (x ^^^ y) := by
  rcases a with a|a <;> rcases b with b|b <;> simp [EitherZero,a,b]

theorem rawMove (F : List Gate) (i : Nat) (x y : Mask) :
    rawIn F i x = rest i (rawIn F (place F y i) x) := by
  apply BitVec.eq_of_getLsbD_eq;intro t _
  apply Bool.eq_iff_iff.mpr
  rw [rawBit,restBit,rawBit]
  exact ⟨fun ⟨m,a,b⟩ => ⟨a,m,moved a,b⟩,fun ⟨a,m,_,b⟩ => ⟨m,a,b⟩⟩

theorem restXor (i : Nat) (x y : Mask) : rest i (x ^^^ y) = rest i x ^^^ rest i y := by
  unfold rest seeAt;bv_decide

theorem enterMove (F : List Gate) (i : Nat) (g : Gate) :
    incoming F i g = rest i (incoming F (place F (val g) i) g) := by
  rw [incoming,incoming,restXor,←rawMove,←rawMove]

/-- The contribution of all stage parents is either zero or the same
single stage value, also at the receiving end of a handoff. -/
theorem stagePart (p : Valid F) (b : Tight F D) (d : Pair F D i h j k)
    (eq : T = incoming F i h) (base : T ∈ stage F)
    (o : D (block r)) (m : g ∈ F) (s : r ∈ positions) (u : usedAt F r (val g)) (n : val g ∉ stage F) :
    EitherZero T (incoming F r g) := by
  have c := charged s u n
  have z : EitherZero T (incoming F (place F (val g) r) g) := by
    by_cases e : incoming F (place F (val g) r) g = 0
    · exact .inl e
    have a : ∃ t, (incoming F (place F (val g) r) g).getLsbD t := by
      apply Classical.byContradiction;intro v
      apply e;apply BitVec.eq_of_getLsbD_eq;intro t _
      simpa using (Bool.eq_false_iff.mpr (fun w => v ⟨t,w⟩) :
        (incoming F (place F (val g) r) g).getLsbD t = false)
    obtain ⟨t,a⟩ := a
    have y := d.only _ _ (movedIn o) m c (lostEntry p ((portBit p m c).mp a))
    right
    rcases y with y|y
    · exact (congrArg (fun v : Nat × Gate => incoming F v.1 v.2) y).trans eq.symm
    exact (congrArg (fun v : Nat × Gate => incoming F v.1 v.2) y).trans
      ((sameIn p b d).symm.trans eq.symm)
  rw [enterMove]
  rcases z with z|z
  · left;simp [z,rest,seeAt]
  rw [z];exact splitStage p s base

def Narrow (F : List Gate) (D : Region) (T : Mask) :=
  ∀ i ∈ positions, D (block i) → ∀ x ∈ wires F, usedAt F i x → x ∉ stage F → EitherZero T (rest i x)

theorem narrow (p : Valid F) (b : Tight F D) (d : Pair F D i h j k)
    (eq : T = incoming F i h) (base : T ∈ stage F) : Narrow F D T := by
  intro r s oo x m u n
  let P := fun x : Mask => usedAt F r x → x ∉ stage F → EitherZero T (rest r x)
  suffices P x from this u n
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ y _ _ z => (z ((stageInfo p.fr).1 y)).elim
  intro g mg l v y o
  have a := stagePart p b d eq base oo mg s y o
  obtain ⟨w,z⟩ := p.closed g mg r s y
  have one (x : Mask) (h : x ∉ stage F → EitherZero T (rest r x)) :
      EitherZero T (rest r x ^^^ rawIn F r x) := by
    by_cases q : x ∈ stage F
    · left;simp [rawIn,q]
    simpa [rawIn,q] using h q
  have y1 := xorClosed a (xorClosed (one _ (l w)) (one _ (v z)))
  rw [val,restXor]
  rw [incoming] at y1
  rwa [show rest r g.1 ^^^ rest r g.2 =
    rawIn F r g.1 ^^^ rawIn F r g.2 ^^^
    (rest r g.1 ^^^ rawIn F r g.1 ^^^ (rest r g.2 ^^^ rawIn F r g.2)) by bv_decide]

theorem narrow90 (p : Valid F) (b : routedCost F ≤ 90) (a : 0 < repeats F) :
    ∃ T ∈ stage F, T ≠ 0 ∧ Narrow F whole T := by
  obtain ⟨t,i,h,e,v⟩ := startBit p a
  obtain ⟨j,k,d,_⟩ := pair p (tight90 p b) trivial e v
  obtain ⟨n,y⟩ := oneMask p (tight90 p b) d e
  exact ⟨_,y,n,narrow p (tight90 p b) d rfl y⟩

#print axioms narrow90

end
end MC.Cut.Strip.Flow
