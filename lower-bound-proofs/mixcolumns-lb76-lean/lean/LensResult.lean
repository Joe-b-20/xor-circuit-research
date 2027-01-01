import LensPressure
import LensExamples
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {G F : List Gate}

/-- The same fresh subprogram must satisfy every condition. -/
structure Candidate (F : List Gate) : Prop where
  valid : Valid F
  low : 76 ≤ F.length
  high : F.length ≤ 87
  affectedPos : 0 < (affected F).length
  total : 88 + absent F + 2 * (affected F).length ≤ F.length + repeats F
  projected : 88 + blanks F + roots F ≤ F.length + repeats F
  adjacent : ∃ g ∈ F, 1 < loadAt F g ∧ touches F g
  localCost : ∃ r ∈ affected F, 3 ≤ frequency F r ∧ lostIn F r none < frequency F r
  common : routedCost F ≤ 91 → ∃ r, affected F = [r] ∧
    ∀ g ∈ F, 1 < weightAt F g → ∃ i ∈ usesAt F g, block i = r
  rebuilt : 88 + absent (Zones.rebuild F outputs) + Zones.blanks F ≤ F.length + Zones.copies F
  foreignBit : ∃ t i h, entry F t i h ∧ (val h).getLsbD t
  cancelled : ∃ tag, Record F (originKey false) (F.map tag) ∧ 0 < lostCount false F tag

theorem necessary (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.Sublist G ∧ wires G ⊆ wires F ∧ Candidate F := by
  obtain ⟨F,f,K,s,w,a⟩ := allCircuits h
  have p : Valid F := ⟨a.correct,a.fresh⟩
  have l := Nat.le_trans s.length_le v
  have y := transfer p l
  have u : 0 < repeats F := by omega
  have b := physical p
  have d := discountBound F
  refine ⟨F,s,w,p,MC.unrestricted76 p.ok,l,anyBad p u,by omega,bound p,edgeFound p l,
    overloaded p l,concentrated p u,rebuilt88 p.ok,startBit p u,f,a.record,?_⟩
  apply Nat.lt_of_not_ge;intro e
  have := noLoss88 p.ok p.fr a.record (by omega);omega

theorem goal : MC.Optimal88 ↔ ¬∃ F, Candidate F := by
  constructor
  · rintro h ⟨F,a⟩
    have := h.2 F a.valid.ok;have := a.high;omega
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,_,a⟩ := necessary h (by omega)
  exact n ⟨F,a⟩

/-- If an 87-gate implementation has exactly three or four net repeats,
all multiply charged gates touch the very same block. -/
theorem four (p : Valid F) (s : F.length ≤ 87) (u : repeats F ≤ absent F + 4) :
    3 + absent F ≤ repeats F ∧
    ∃ r, affected F = [r] ∧ 3 ≤ frequency F r ∧
      ∀ g ∈ F, 1 < weightAt F g → ∃ i ∈ usesAt F g, block i = r := by
  have y := transfer p s;have z := Routes.balance F
  obtain ⟨r,m,a⟩ := concentrated p (by omega) (by omega)
  obtain ⟨k,d,b,_⟩ := overloaded p s
  rw [m] at d
  have e := List.mem_singleton.mp d;subst k
  exact ⟨by omega,r,m,b,a⟩

theorem twoPerBlock (p : Valid F) (q : ∀ r ∈ affected F, frequency F r ≤ 2) : 88 ≤ F.length :=
  allBlocks88 p (fun r m => .inl (q r m))

#print axioms necessary
#print axioms goal
#print axioms four
#print axioms twoPerBlock
end
end MC.Cut.Strip.Lens
