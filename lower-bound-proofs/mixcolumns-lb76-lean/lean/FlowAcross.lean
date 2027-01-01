import FlowPromote
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

/-- Recover the origin of a projected wire after zero and transfer
elimination. A surviving nonstage mask must still have a paid producer
in its block. -/
def Issued (F : List Gate) (r : Nat) (x : Mask) :=
  ∃ i g, paid F seeAt i g ∧ block i = r ∧ seeAt i (val g) = x

theorem fromRun (F : List Gate) (s : i ∈ positions) (x : Mask)
    (m : x ∈ (runInk F F seeAt i F).map val) : Issued F (block i) x := by
  obtain ⟨q,b,e⟩ := List.mem_map.mp m
  obtain ⟨g,y,rfl⟩ := List.mem_map.mp b
  obtain ⟨a,c⟩ := List.mem_filter.mp y
  obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp c
  exact ⟨i,g,⟨a,List.mem_filter.mpr ⟨s,d⟩,z⟩,rfl,(Lens.linear _ _).symm.trans e⟩

theorem issued (p : Valid F) (s : i ∈ positions) (m : x ∈ wires F) (u : usedAt F i x)
    (n : seeAt i x ≠ 0) (b : seeAt i x ∉ stage F) : Issued F (block i) (seeAt i x) := by
  have q := ordinary p whole
  have c := (run p q s (ready p q s) (List.Subset.refl _) p.ok.1).2 _ m u
  rcases List.mem_append.mp c with v|v
  · exact fromRun _ s _ v
  have z := (List.mem_append.mp ((List.mem_cons.mp v).resolve_left n)).resolve_left b
  rw [Bundle.carry] at z;split at z
  next d =>
    have y : i=1 ∨ i=4 := by simpa [dropHigh] using d
    have r : i-1 ∈ positions := by rcases y with rfl|rfl <;> decide
    have a := (List.mem_append.mp (List.mem_filter.mp z).1).resolve_right b
    rw [←blockEq d];exact fromRun F r _ a
  contradiction

theorem overlap (s : i ∈ positions) (t : j ∈ positions) (e : block i ≠ block j)
    (h : seeAt j x = x) : singleLane (seeAt i x) := by
  have w : ∀ a ∈ positions, ∀ b ∈ positions, block a ≠ block b →
      (positions.any fun k => Lens.window a &&& Lens.window b &&& stripe k ==
        Lens.window a &&& Lens.window b) := by native_decide
  obtain ⟨k,z,l⟩ := List.any_eq_true.mp (w _ s _ t e)
  have a := beq_iff_eq.mp l
  unfold seeAt at *
  exact laneOf z (by bv_decide)

/-- Projection of any shared subcomputation into the intersection
of two different blocks can be installed recursively in the stage,
provided the other block is unaffected. -/
theorem crossReach (p : Valid F) (s : i ∈ positions) (t : j ∈ positions)
    (e : block i ≠ block j) (c : ¬crosses F (block j))
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) (n : seeAt i x ≠ 0) :
    Reach F seeAt (seeAt i x) := by
  let P := fun x : Mask => x ∈ wires F → usedAt F i x → usedAt F j x → seeAt i x ≠ 0 →
    Reach F seeAt (seeAt i x)
  suffices P x from this m u v n
  apply ancestors (P:=P) p.ok.1 _ _ m
  · intro x a _ _ _ _ n
    exact .base ((baseMem p s ((stageInfo p.fr).1 a)).resolve_left n)
  intro g mg l r w y z d
  by_cases b : seeAt i (val g) ∈ stage F
  · exact .base b
  have out : val g ∉ stage F := fun u => b ((baseMem p s u).resolve_left d)
  have a := overlap s t e (withinBlock p t c w out z)
  obtain ⟨l1,r1⟩ := p.closed g mg _ s y
  obtain ⟨l2,r2⟩ := p.closed g mg _ t z
  obtain ⟨ml,mr⟩ := parents p mg
  have q : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
  by_cases d1 : seeAt i g.1 = 0
  · rw [q,d1] at d ⊢
    simpa using r mr r1 r2 (by simpa using d)
  by_cases d2 : seeAt i g.2 = 0
  · rw [q,d2] at d ⊢
    simpa using l ml l1 l2 (by simpa using d)
  obtain ⟨k,h,hp,_,he⟩ := issued p s w y d b
  rw [←Lens.linear i g] at a ⊢
  exact .more (k:=pairAt i g) a (l ml l1 l2 d1) (r mr r1 r2 d2) hp
    (he.trans (Lens.linear i g).symm)

/-- A clean block cannot share a surviving equal mask with another
block when the projected plan already saturates the lower bound. -/
theorem different (p : Valid F) (s : i ∈ positions) (t : j ∈ positions)
    (e : block i ≠ block j) (c : ¬crosses F (block j))
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) (n : x ≠ 0) (b : x ∉ stage F)
    (a : 88 + Lens.saving F (active F seeAt) = routedCost F) : seeAt i x ≠ x := by
  intro y
  have z := withinBlock p t c m b v
  have n1 : seeAt i x ≠ 0 := by rwa [y]
  have n2 : seeAt j x ≠ 0 := by rwa [z]
  have q := crossReach p s t e c m u v n1
  obtain ⟨l,g,mg,eg,hg⟩ := issued p s m u n1 (by rwa [y])
  obtain ⟨r,h,mh,eh,hh⟩ := issued p t m v n2 (by rwa [z])
  have d : (l,g) ≠ (r,h) := by
    intro w
    have eq : l = r := congrArg Prod.fst w
    exact e (eg.symm.trans ((congrArg block eq).trans eh))
  have := bonus p (ordinary p whole) q ⟨l,g,r,h,mg,mh,d,hg,hh.trans (z.trans y.symm)⟩
  omega

#print axioms different

end
end MC.Cut.Strip.Flow
