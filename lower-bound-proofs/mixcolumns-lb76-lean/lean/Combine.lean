import RankBoundary
import SpanResult
namespace MC.Cut.Strip.RankEdit.Pair
open Routes Lens Flow Trail Portals Harbor Fold.Bridge
variable {F G : List Gate}

theorem rank77 (p : Valid F) (l : F.length ≤ 77) : Independent3 F :=
  (Fold.Bridge.ranks p (by omega)).resolve_right (fun k => by have := pairCase78 p k;omega)

theorem at93 (p : Valid F) (l : F.length ≤ 77) (v : Routes.routedCost F ≤ 93) :
    survivors F := by
  obtain ⟨_,_,_,_,r,s,h⟩ := Fold.Bridge.boundary93 p (by omega) v
  obtain ⟨q,t,X,b,_,d⟩ := h
  apply boundary p (rank77 p l)
  refine ⟨r,s,X,fun _ _ m => q.cover _ (Harbor.affectedOf p m),b.count,b.st,b.imports,?_⟩
  rcases d with ⟨a,h,_⟩|⟨v,_,_,a,b,c,e,k⟩|⟨Y,u,_⟩
  · exact .inl ⟨a,h⟩
  · exact .inr (.inl ⟨v,a,b,c,e,k⟩)
  exact .inr (.inr ⟨Y,u.st,u.imports⟩)

theorem frontier (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Routes.Valid F ∧ 76 ≤ F.length ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
      (Routes.routedCost F ≤ 93 → survivors F) := by
  obtain ⟨F,p,n,ind,y⟩ := viaRanks Fold.Bridge.ranks h l
  exact ⟨F,p,MC.unrestricted76 p.ok,n,ind,y,at93 p (by omega)⟩
#print axioms frontier
end MC.Cut.Strip.RankEdit.Pair
