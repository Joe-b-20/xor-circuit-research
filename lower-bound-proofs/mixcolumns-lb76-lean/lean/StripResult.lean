import StripAsym
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back
set_option maxHeartbeats 3000000
set_option maxRecDepth 7800
variable {F G : List Gate} {U : Word} {tag : Gate → Mask}

/-- All four comparisons refer to the same circuit and the same tags. -/
structure Profile (F : List Gate) (tag : Gate → Mask) (K : List (Gate × Nat)) : Prop where
  correct : Computes F
  fresh : Fresh F
  record : Record F (originKey false) (F.map tag)
  readout : Reads false F tag
  traced : Paths F tag K
  count : K.length = duplicates F tag
  cost : F.length + K.length = 83 + overhead F tag
  cap : K.length ≤ (repeated F tag).length * (dirty F tag).length
  one : 87 + reserve F tag ≤ F.length + K.length + Back.gain F tag 1
  four : 87 + reserve F tag ≤ F.length + K.length + Back.gain F tag 4
  both : 90 + reserve F tag ≤ F.length + K.length + Back.gain F tag 1 + Back.gain F tag 4

theorem profile (h : Computes F) (fr : Fresh F) : ∃ tag K, Profile F tag K := by
  obtain ⟨f,K,a,b,c,d,e,t⟩ := freshProgram h fr
  obtain ⟨x,y,z⟩ := Back.joint (tag:=f) ⟨asRun h,fr,a⟩ rfl
  rw [← d] at x y z
  exact ⟨f,K,h,fr,a,b,c,d,e,t,x,y,z⟩

theorem allCircuits (h : Computes G) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K := by
  obtain ⟨F,s,w,r,l⟩ := reduce h.1
  obtain ⟨f,K,a⟩ := profile (F:=F) ⟨w,fun x o => l (h.2 x o)⟩ r
  exact ⟨F,f,K,s,l,a⟩

theorem challenge (h : Computes G) (n : G.length ≤ 87) :
    ∃ F tag K, F.Sublist G ∧ Profile F tag K ∧
      overhead F tag ≤ 4 + K.length ∧ (G.length ≤ 76 → 7 + overhead F tag ≤ K.length) ∧
      (lostCount false F tag = 0 →
        83 ≤ F.length ∧ 3 + reserve F tag ≤ Back.gain F tag 1 + Back.gain F tag 4 ∧
        (G.length ≤ 86 → 0 < Back.gain F tag 1 ∧ 0 < Back.gain F tag 4) ∧
        (Back.gain F tag 1 = 0 ∨ Back.gain F tag 4 = 0 → F.length = 87 ∧ reserve F tag = 0)) := by
  obtain ⟨F,f,K,s,a,b⟩ := allCircuits h
  have d := b.cost
  have l := s.length_le
  refine ⟨F,f,K,s,b,by omega,by omega,?_⟩
  intro z
  have m := b.one
  have t := b.four
  have k := b.both
  have x := (clean b.correct b.fresh b.record z).1
  have y := b.count
  omega

theorem control :
    Back.gain witness Example.tag 1 = 4 ∧ Back.gain witness Example.tag 4 = 3 ∧
    reserve witness Example.tag = 0 ∧ overhead witness Example.tag = 5 ∧
    duplicates witness Example.tag = 0 ∧ (dirty witness Example.tag).length = 0 := by native_decide
#print axioms MC.Cut.Strip.allCircuits
#print axioms MC.Cut.Strip.challenge
#print axioms MC.Cut.Strip.control
end MC.Cut.Strip
