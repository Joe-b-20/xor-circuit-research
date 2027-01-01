import FlowMove
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

/-- A bit that enters at just one physical gate costs at least three
extra charges, even if its first use is unique. -/
theorem threeIn (p : Valid F) (q : Sole F D t h) (oi : D (block i)) (e : Lens.entry F t i h) :
    ¬Tight F D := by
  intro b
  obtain ⟨j,k,m,u,a,w,eq,n⟩ := nextUse p e q.active
  have oj : D (block j) := eq.symm ▸ oi
  have d := forceUnique p b q oi oj e m u a w
  have v := follows p q d oj m u a w
  have n1 := nonstage e.2.1
  have n2 := nonstage u
  have y := b _ (pushLegal p q d n1 n2 v)
  obtain ⟨r,g,l,s,c,z,eq2,ng⟩ := nextGate p m u a v
  have orr : D (block r) := eq2.symm ▸ oj
  let P := fee F D (push F t h k)
  have b1 : ¬P i h := by simp [P,fee,oi,active,tax,firstZero (k:=k) n1 e.2.2.1]
  have b2 : ¬P j k := by simp [P,fee,oj,active,tax,secondZero (h:=h) n2 a v]
  have b3 : ¬P r g := by
    have o := secondZero (h:=h) n2 c v
    rcases z with z|z <;> rw [z] at o <;> simp [P,fee,orr,active,tax,o]
  have small : Lens.saving F P ≤ 2 := y
  rcases twoOnly small e.1 e.2.1 b1 m u b2 n l s b3 with f|f
  · have eq : g = h := congrArg Prod.snd f
    subst g;exact noCycle p e.1 m w z
  exact ng (congrArg Prod.snd f.symm)

theorem twice (p : Valid F) (b : Tight F D) (oi : D (block i)) (e : Lens.entry F t i h)
    (v : (val h).getLsbD t) : ∃ j k, D (block j) ∧ Lens.entry F t j k ∧ h ≠ k := by
  apply Classical.byContradiction;intro n
  have q : Sole F D t h := ⟨v,fun j g a l => Classical.byContradiction fun w =>
    n ⟨j,g,a,l,Ne.symm w⟩⟩
  exact threeIn p q oi e b

theorem three (p : Valid F) (q : Pivot F t h) (e : Lens.entry F t i h) :
    91 ≤ routedCost F := by
  apply Nat.le_of_not_gt;intro n
  have y : Sole F whole t h := ⟨q.active,fun i g _ => q.only i g⟩
  exact threeIn p y trivial e (tight90 p (by omega))

#print axioms three

end
end MC.Cut.Strip.Flow
