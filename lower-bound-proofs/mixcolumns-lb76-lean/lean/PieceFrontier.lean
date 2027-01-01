import PieceCanonical
import DualFrontier

namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 5200000
set_option maxRecDepth 6900
variable {F T G : Program} {e a : Int} {t : Bool} {U : Word}

structure Laws (t : Bool) (F T : Program) : Prop where
  circuit : ∃ S, Interface t F S
  parity : ∃ L B, FullPartition t F T L B
  responses : ∀ D, Additive D → ∃ L B, Response t F T D L B ∧
    ∀ p ∈ B, leaves (!t) T (signal t p.word) ≤ excess T (signal t p.word) + 2 ∧
    (efficient p = true ↔ leaves (!t) T (signal t p.word) = excess T (signal t p.word) + 2)
  high : ∀ D, Additive D → (exposed t D).length ≤ mass (!t) T D + 16 ∧
    ((exposed t D).length < 64 → (exposed t D).length ≤ mass (!t) T D + 14) ∧
    (Minimal (exposed t D) → (exposed t D).length ≤ mass (!t) T D + 2) ∧
    3*(exposed t D).length ≤ 4*mass (!t) T D + 2*(available t (exposed t D)).length

theorem laws (q : Duality t F T U) (z : (mass (!t) T oddMask : Int) = 2*X T) :
    Laws t F T := by
  refine ⟨interfaceOf q.ok q.fr,fullPartition q z,?_,?_⟩
  · intro D b
    obtain ⟨L,B,r⟩ := response q b
    exact ⟨L,B,r,fun _ m => localBalance q r m⟩
  intro D b
  obtain ⟨L,_,m,s⟩ := responds q b
  have n := exposedND t D
  have i : exposed t D ⊆ core t := fun _ h => (List.mem_filter.mp h).1
  obtain ⟨u,v⟩ := slackBound n i s
  rw [← m]
  exact ⟨u,v,minimalCost n s,(packingBound n i s).1⟩

theorem common (h : Stable F T e a) : Laws false F T ∧ Laws true T F := by
  obtain ⟨_,_,p,q,y,z⟩ := both h
  exact ⟨laws p y,laws q z⟩

def Remaining76 (F T : Program) (e a : Int) :=
  Dual.Remaining76 F T e a ∧ Laws false F T ∧ Laws true T F
def Candidate88 (F T : Program) (e a : Int) :=
  Dual.Candidate88 F T e a ∧ Laws false F T ∧ Laws true T F

theorem frontier76 (hc : Computes G) (n : G.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p⟩ := Dual.frontier76 hc n
  exact ⟨F,T,e,a,p,common p.1.1.1⟩

theorem below88 (hc : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ G.length := by
  obtain ⟨F,T,e,a,p,l⟩ := Dual.below88 hc n
  exact ⟨F,T,e,a,⟨p,common p.1.1.1⟩,l⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Dual.criterion77.mp h ⟨F,T,e,a,p⟩
  intro k g h
  apply Nat.le_of_not_gt;intro m
  exact k (frontier76 h (by omega))

/-- The nonexistence statement on the right is open. -/
theorem criterion88 : MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Dual.criterion88.mp h ⟨F,T,e,a,p⟩
  intro k
  refine ⟨upper88,?_⟩
  intro g h
  apply Nat.le_of_not_gt;intro m
  obtain ⟨F,T,e,a,p,_⟩ := below88 h (by omega)
  exact k ⟨F,T,e,a,p⟩

#print axioms MC.Pieces.common
#print axioms MC.Pieces.frontier76
#print axioms MC.Pieces.criterion77
#print axioms MC.Pieces.criterion88
end MC.Pieces
