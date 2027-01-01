import ArmLimit

namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 1800000
set_option maxRecDepth 5700
variable {F T G : List Gate} {e a : Int}

structure Direction (t : Bool) (F T : List Gate) : Prop where
  localBound : ∀ x, need t (rich t F) x ≤ degreeAt F x
  allSets : ∀ B : Word, B.Nodup → B ⊆ core t →
    cost t (rich t F) B ≤ 2*B.length + overflowAt t F
  volume : 9*((rich t F).length : Int) ≤ Rim.load t F
  planeBound : ∀ i, i < 8 →
    2*pop t F i + 3*pop t F (nextSite t i) ≤ 8 + overflowAt t F
  cross : ∀ i, 2 ≤ pop t F i → 1 ≤ pop t F (nextSite t i) →
    1 ≤ pop (!t) T i → 1 ≤ pop (!t) T (nextSite (!t) i) → 1 ≤ overflowAt t F

structure Limits (F T : List Gate) : Prop where
  front : Direction false F T
  back : Direction true T F
  matched : ∀ B : Board, B.Nodup → B ⊆ boundaryPairs →
    cost false (rich false F) (primary B) + cost true (rich true T) (Reverse.side B) ≤
      3*B.length + (overflowAt false F + overflowAt true T)
  localLimit : ∀ i, i < 7 →
    pop false F i + pop true T i + pop false F (i+1) ≤ 4 ∧
    pop true T (i+1) + pop false F (i+1) + pop true T i ≤ 4
  joint : (rich false F).length + (rich true T).length ≤ 18
  low : overflowAt false F + overflowAt true T ≤ 1 →
    (rich false F).length + (rich true T).length ≤ 17
  small : F.length = 76 →
    (rich false F).length ≤ 8 ∧ (rich true T).length ≤ 10 ∧
    (rich false F).length + (rich true T).length ≤ 17

theorem limits (s : Stable F T e a) : Limits F T := by
  obtain ⟨_,_,p,q⟩ := paired s
  exact ⟨⟨bound p,fun _ => capacity p,nine p,fun _ => inputBudget p,fourSites p q⟩,
    ⟨bound q,fun _ => capacity q,nine q,fun _ => inputBudget q,fourSites q p⟩,
    fun _ => jointCapacity s,triples s,Demand.total s,lowTotal s,limit76 s⟩

def Candidate88 (F T : List Gate) (e a : Int) :=
  Pieces.Candidate88 F T e a ∧ Limits F T

def Remaining76 (F T : List Gate) (e a : Int) :=
  Pieces.Remaining76 F T e a ∧ Limits F T ∧
    (rich false F).length ≤ 8 ∧ (rich true T).length ≤ 10 ∧
    (rich false F).length + (rich true T).length ≤ 17

theorem below88 (hc : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ G.length := by
  obtain ⟨F,T,e,a,p,l⟩ := Pieces.below88 hc n
  exact ⟨F,T,e,a,⟨p,limits p.1.1.1.1⟩,l⟩

theorem frontier76 (hc : Computes G) (n : G.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p⟩ := Pieces.frontier76 hc n
  have s := p.1.1.1.1
  exact ⟨F,T,e,a,p,limits s,limit76 s p.1.1.1.2.1⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Pieces.criterion77.mp h ⟨F,T,e,a,p⟩
  intro no g h
  apply Nat.le_of_not_gt;intro m
  exact no (frontier76 h (by omega))

/-- Nonexistence on the right is still open. -/
theorem criterion88 : MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Pieces.criterion88.mp h ⟨F,T,e,a,p⟩
  intro no
  refine ⟨upper88,?_⟩
  intro g h
  apply Nat.le_of_not_gt;intro m
  obtain ⟨F,T,e,a,p,_⟩ := below88 h (by omega)
  exact no ⟨F,T,e,a,p⟩
#print axioms MC.Demand.frontier76
#print axioms MC.Demand.criterion77
#print axioms MC.Demand.criterion88
end MC.Demand
