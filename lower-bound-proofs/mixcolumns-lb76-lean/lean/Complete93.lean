import TriConnect
import Combine

namespace MC.Cut.Strip.Fold.Triad
open Routes Lens Flow Trail Portals Harbor Bridge

theorem historical : Earlier := by
  refine ⟨fun p => Bundle.cost88 p,fun p l => Bridge.ranks p l,
    fun p h => Harbor.affectedOf p h,fun b p => Fold.armsTwo b p,
    fun p h v => Bridge.boundary93 p h v⟩

theorem unrestricted93 {G : List Gate} (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ 76 ≤ F.length ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
      (94 ≤ routedCost F ∨ (routedCost F = 93 ∧ Remaining F)) := by
  obtain ⟨F,p,n,q,y,c⟩ := through93 historical h l
  exact ⟨F,p,MC.unrestricted76 p.ok,n,q,y,c⟩

#print axioms unrestricted93
end MC.Cut.Strip.Fold.Triad
