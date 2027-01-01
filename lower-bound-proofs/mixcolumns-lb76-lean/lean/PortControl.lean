import PortCapacity
import PortFrontier
import PortExample
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2300000
set_option maxRecDepth 6400

theorem witnessWidths :
    (Example.tags.filter (wide 3)).length = 3 ∧
    (Example.tags.filter (wide 5)).length = 3 ∧
    (Example.tags.filter (wide 6)).length = 0 ∧
    (witness.filter (wide 3 ∘ Example.tag)).map val =
      [0x80800000,0x80000080,0x8080] := by native_decide

/-- A common rank bill for all widely shared gates, including families
whose intersections reuse positions. -/
theorem wideCandidate {G : List Gate} (h : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a U tag, Candidate88 F T e a ∧ F.length ≤ G.length ∧
      Conditions false F T U tag ∧
      (U.filter (wide 3)).length + 5 ≤ 2 ^ (4 + lostCount false F tag) ∧
      (U.filter (wide 6)).length + 1 ≤ 2 ^ lostCount false F tag ∧
      (lostCount false F tag = 0 →
        (U.filter (wide 3)).length ≤ 11 ∧ (U.filter (wide 6)).length = 0 ∧
        containsAll [unit 7,unit 15,unit 23,unit 31] (F.filter (wide 3 ∘ tag))) ∧
      (∀ D : Word, D ⊆ (F.filter (wide 3 ∘ tag)).flatMap eqn →
        IndependentAt 0x7f7f7f7f D →
        21 + extraUses false F tag + 2*D.length ≤ sharedCost U) := by
  obtain ⟨F,T,e,a,p,l⟩ := below88 h n
  have s : Stable F T e a := p.1.1.1.1.1.1.1
  obtain ⟨U,tag,c⟩ := p.2.1
  obtain ⟨r,q⟩ := wideLimits c.pair c.tags s.minimum
  refine ⟨F,T,e,a,U,tag,p,l,c,r,q,noLoss c.pair c.tags s.minimum,?_⟩
  intro D m d
  have w := hub c.pair c.tags m d
  have g := c.demand87
  omega
#print axioms MC.Ports.wideCandidate
#print axioms MC.Ports.witnessWidths
end MC.Ports
