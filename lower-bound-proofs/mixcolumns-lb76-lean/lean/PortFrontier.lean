import PortExtra
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2350000
set_option maxRecDepth 7000

structure Conditions (t : Bool) (F T : List Gate) (U : Word) (tag : Gate → Mask) : Prop where
  pair : Duality t F T U
  reads : Reads t F tag
  tags : U = F.map tag
  cost : F.length + sharedCost U = 108 + extraUses t F tag + 2*lostCount t F tag
  demand87 : 21 + extraUses t F tag + 2*lostCount t F tag ≤ sharedCost U
  demand76 : F.length ≤ 76 → 32 + extraUses t F tag + 2*lostCount t F tag ≤ sharedCost U
  test : ∀ K : Nat → Word, (∀ i, i < 8 → Additional t U i (K i)) →
    ∀ Q, Schedule t F tag Q →
      21 + (positions.map (fun i => (K i).length)).sum +
        (positions.map (fun i => excess (project i) t F tag)).sum +
        2*(Q.map charge).sum ≤ sharedCost U
  localCost : ∀ i, i < 8 →
    mass (!t) T (project i).lit = floorAt t i + priceAt t F tag i ∧ priceAt t F tag i = tallyAt T i
  restriction : ∀ i, i < 8 → mass (!t) T (project i).lit ≤ floorAt t i + 1 →
    Closed (project i) t F tag
  disjoint : ∀ i j, i < 8 → j < 8 → basisMask t i &&& basisMask t j = 0 →
    ∀ g ∈ F, (project i).lit (tag g) → (project j).lit (tag g) →
      floorAt t i + floorAt t j + 4 ≤ mass (!t) T (project i).lit + mass (!t) T (project j).lit
  helperSets : ∀ L : List Choice3, (L.map Prod.fst).Nodup → (∀ w ∈ L, Valid t F w) →
    let d := mass (!t) T (series t L).lit
    4*L.length ≤ d + Demand.overlaps t (L.map Prod.fst) ∧ d ≤ 4*L.length

variable {F T G : List Gate} {t : Bool} {U : Word} {e a : Int}
theorem conditions (p : Duality t F T U) (least : Least T.length) (n : F.length ≤ 87) :
    ∃ tag, Conditions t F T U tag := by
  obtain ⟨tag,eq,b⟩ := realize p.ok p.fr p.recd
  have m := net p least eq
  refine ⟨tag,p,b,eq,m,by omega,by omega,fun K k _ q => necessary p eq K k q n,
    fun _ i => (account p eq i).2,fun _ i => low p eq i,
    fun _ _ i j d _ r => four p eq i j d r,?_⟩
  intro L nd ok
  dsimp only
  rw [series_lit]
  exact unionBounds p L nd ok

def Joint (F T : List Gate) := (∃ U f, Conditions false F T U f) ∧ (∃ V g, Conditions true T F V g)
theorem joint (s : Stable F T e a) (n : F.length ≤ 87) : Joint F T := by
  obtain ⟨U,V,p,q⟩ := paired s
  exact ⟨⟨U,conditions p (s.sameLength.symm ▸ s.minimum) n⟩,
    ⟨V,conditions q s.minimum (by rw [s.sameLength];exact n)⟩⟩

def Candidate88 (F T : List Gate) (e a : Int) := Family.Candidate88 F T e a ∧ Joint F T
def Remaining76 (F T : List Gate) (e a : Int) := Family.Remaining76 F T e a ∧ Joint F T

theorem below88 (hc : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a, Candidate88 F T e a ∧ F.length ≤ G.length := by
  obtain ⟨F,T,e,a,p,l⟩ := Family.below88 hc n
  exact ⟨F,T,e,a,⟨p,joint p.1.1.1.1.1.1 (by omega)⟩,l⟩

theorem frontier76 (hc : Computes G) (n : G.length ≤ 76) :
    ∃ F T e a, Remaining76 F T e a := by
  obtain ⟨F,T,e,a,p⟩ := Family.frontier76 hc n
  have h : F.length = 76 := p.1.1.1.1.1.2.1
  exact ⟨F,T,e,a,p,joint p.1.1.1.1.1.1 (by omega)⟩

theorem criterion77 :
    (∀ gs, Computes gs → 77 ≤ gs.length) ↔ ¬ ∃ F T e a, Remaining76 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Family.criterion77.mp h ⟨F,T,e,a,p⟩
  intro no g h
  apply Nat.le_of_not_gt;intro m
  exact no (frontier76 h (by omega))

theorem criterion88 : MC.Optimal88 ↔ ¬ ∃ F T e a, Candidate88 F T e a := by
  constructor
  · rintro h ⟨F,T,e,a,p,_⟩
    exact Family.criterion88.mp h ⟨F,T,e,a,p⟩
  intro no
  refine ⟨upper88,?_⟩
  intro g h
  apply Nat.le_of_not_gt;intro m
  obtain ⟨F,T,e,a,p,_⟩ := below88 h (by omega)
  exact no ⟨F,T,e,a,p⟩

/-- This is an exact reduction to a bound on sharing. The right side is open. -/
theorem sharingCriterion :
    MC.Optimal88 ↔ ∀ F T U tag, Duality false F T U → Least T.length → U = F.map tag →
      sharedCost U ≤ 20 + extraUses false F tag + 2*lostCount false F tag := by
  constructor
  · intro h F T U tag p l v
    have n := h.2 F (show Computes F from ⟨p.ok.1,fun _ m =>
      p.ok.2 (List.mem_append.mpr (.inr m))⟩)
    have k := net p l v;omega
  intro h
  apply criterion88.mpr
  rintro ⟨F,T,e,a,p,q⟩
  have s : Stable F T e a := p.1.1.1.1.1.1
  obtain ⟨U,tag,c⟩ := q.1
  have j := h _ _ _ _ c.pair (s.sameLength.symm ▸ s.minimum) c.tags
  have w := c.demand87;omega
#print axioms MC.Ports.sharingCriterion
#print axioms MC.Ports.criterion88
end MC.Ports
