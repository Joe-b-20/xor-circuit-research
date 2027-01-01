import RouteGrowth
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3500000
set_option maxRecDepth 8600
variable {F G : List Gate}

def Split (F : List Gate) :=
  (leftSide F = 1 ∧ rightSide F = 3) ∨ (leftSide F = 2 ∧ rightSide F = 2) ∨
    (leftSide F = 3 ∧ rightSide F = 1)

theorem tight (p : Valid F) (h : routedCost F = 87) : Split F := by
  have a := firstSmall p
  have b := secondSmall p
  have l := splitBound p
  have t := sidePositive p
  unfold routedCost at h
  unfold Split
  omega

/-- The two obstructions at sizes through 86 must occur in the same
fresh subprogram. Neither estimate assumes either obstruction absent. -/
theorem simultaneous (h : Computes G) (v : G.length ≤ 86) :
    ∃ F tag K, F.Sublist G ∧ Profile F tag K ∧
      76 ≤ F.length ∧ 0 < lostCount false F tag ∧
      87 + absent F ≤ F.length + repeats F ∧ repeats F ≤ exposure F ∧
      87 + Zones.blanks F ≤ F.length + Zones.copies F ∧
      0 < repeats F ∧ 0 < Zones.copies F ∧ ¬Stays G ∧ ¬Zones.ClosedAt G := by
  obtain ⟨F,f,K,s,_,a,r,b,l,_,q,_,u,_⟩ := allPrograms h
  obtain ⟨g,_,c,y,z⟩ := u v
  have := s.length_le
  exact ⟨F,f,K,s,a,MC.unrestricted76 a.correct,g,by omega,l,q,by omega,c,y,z⟩

/-- A precise form of the missing strict inequality. -/
theorem criterion88 : MC.Optimal88 ↔
    ∀ F, Valid F → repeats F < (routedCost F - 87) + absent F := by
  constructor
  · intro a F p
    have b := a.2 F p.ok
    have c := balance F
    omega
  intro a
  refine ⟨MC.upper88,?_⟩
  intro G h
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  have p : Valid F := ⟨⟨w,fun x m => v (h.2 _ m)⟩,r⟩
  have b := a F p
  have c := balance F
  have d := route87 p
  have := s.length_le
  omega

#print axioms MC.Cut.Strip.Routes.tight
#print axioms MC.Cut.Strip.Routes.simultaneous
#print axioms MC.Cut.Strip.Routes.criterion88
end MC.Cut.Strip.Routes
