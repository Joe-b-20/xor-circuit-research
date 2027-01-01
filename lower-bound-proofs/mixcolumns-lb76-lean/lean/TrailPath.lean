import TrailSharp
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask}

theorem bitOf (n : T ≠ 0) : ∃ t, T.getLsbD t := by
  apply Classical.byContradiction;intro v
  apply n;apply BitVec.eq_of_getLsbD_eq;intro t _
  simpa using (Bool.eq_false_iff.mpr (fun w => v ⟨t,w⟩) : T.getLsbD t = false)

theorem occupied (q : Exact F T r) (w : T.getLsbD t)
    (m : h ∈ F) (e : 1 < weightAt F h) : (val h).getLsbD t := by
  have y := congrArg (fun x : Mask => x.getLsbD t) (q.contains m e)
  simpa [w] using y

theorem visible (z : seeAt j x = x) (w : x.getLsbD t) : ¬awayAt j t := by
  intro u
  have y : (rest j x).getLsbD t := restBit.mpr ⟨u,w⟩
  simp [Flow.rest,z] at y

theorem uniqueMark (q : Exact F T r) (a : Mark F t (i,h)) (b : Mark F t (j,h)) :
    i = j := by
  by_cases v : i = j
  · exact v
  rcases q.orient a.1 a.2.1 b.2.1 v with x|x
  · exact (visible x.2 b.2.2.2 b.2.2.1).elim
  exact (visible x.2 a.2.2.2 a.2.2.1).elim

theorem sendsTo (q : Exact F T r) (w : T.getLsbD t)
    (m : h ∈ F) (e : 1 < weightAt F h) (n : g ∈ F) (u : i ∈ usesAt F g)
    (v : awayAt i t) (ch : Child h g) :
    Mark F t (place F (val h) i,h) ∧ Sends F t (place F (val h) i,h) (i,g) := by
  have s := (List.mem_filter.mp u).1
  obtain ⟨l,b⟩ := q.valid.closed _ n _ s (used u)
  have z : usedAt F i (val h) := by
    rcases ch with a|a <;> rw [a] <;> assumption
  exact ⟨⟨m,charged s z (Lens.offStage e),moved v,occupied q w m e⟩,n,u,v,ch,rfl⟩

theorem edge (q : Exact F T r) (w : T.getLsbD t) (m : h ∈ F) (e : 1 < weightAt F h)
    (n : g ∈ F) (d : 1 < weightAt F g) (ch : Child h g) :
    ∃ i j, Mark F t (i,h) ∧ Mark F t (j,g) ∧ Sends F t (i,h) (j,g) := by
  obtain ⟨j,_,u,_,_,⟨z,_⟩,_⟩ := q.two n d
  have y : (rest j (val g)).getLsbD t := by rw [z];exact w
  obtain ⟨a,b⟩ := restBit.mp y
  obtain ⟨l,k⟩ := sendsTo q w m e n u a ch
  exact ⟨_,_,l,⟨n,u,a,b⟩,k⟩

def Linearity (F : List Gate) :=
  ∀ h ∈ F, 1 < weightAt F h →
    ∀ g ∈ F, 1 < weightAt F g → Child h g →
    ∀ k ∈ F, 1 < weightAt F k → Child h k → g = k

theorem lines (q : Exact F T r) : Linearity F := by
  intro h m e g n d p k u l b
  obtain ⟨t,w⟩ := bitOf q.nz
  obtain ⟨i,j,f,_,a1⟩ := edge q w m e n d p
  obtain ⟨i',j',f',_,a2⟩ := edge q w m e u l b
  have z := uniqueMark q f f'
  subst i'
  exact (Prod.mk.inj (noFork q.valid q.small t _ _ _ f a1 a2)).2

/-- A repeated child monopolizes the entire outside use, including
consumers that are not themselves shared. -/
theorem exclusive (q : Exact F T r) (w : T.getLsbD t)
    (m : h ∈ F) (e : 1 < weightAt F h) (n : g ∈ F) (d : 1 < weightAt F g)
    (ch : Child h g) (y : k ∈ F) (u : j ∈ usesAt F k) (v : awayAt j t)
    (ck : Child h k) : k = g ∧ (val g).getLsbD t := by
  obtain ⟨i,_,a,b,l⟩ := edge q w m e n d ch
  obtain ⟨a',l'⟩ := sendsTo q w m e y u v ck
  have eq := uniqueMark q a' a
  rw [eq] at l'
  exact ⟨(Prod.mk.inj (noFork q.valid q.small t _ _ _ a l' l)).2,b.2.2.2⟩
#print axioms lines

end
end MC.Cut.Strip.Trail
