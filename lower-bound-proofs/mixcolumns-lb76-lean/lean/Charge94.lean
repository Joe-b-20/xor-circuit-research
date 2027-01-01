import DropSeven
import DropOrdinary
namespace MC.Cut.Strip.Fold.Triad
open Routes Lens Flow Trail Portals Harbor Bridge
noncomputable section
variable {F G : List Gate}

/-- The old boundary classification, including all double entries, is exhausted. -/
theorem charge94 (e : Earlier) (p : Valid F) (l : F.length ≤ 77) : 94 ≤ routedCost F := by
  have ind := (e.rank p (by omega)).resolve_right
    (fun bad => by have := RankEdit.Pair.pairCase78 p bad;omega)
  apply Nat.le_of_not_gt;intro u
  obtain ⟨_,r,s,t,X,c⟩ := e.apply93 p l (by omega)
  by_cases eq : t = 7
  · subst t;exact Drop.sevenCase e.cost p ind c l
  exact Drop.ordinary e.cost p ind c l eq

theorem through94 (e : Earlier) (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧ 94 ≤ routedCost F := by
  obtain ⟨F,p,n,ind,y⟩ := RankEdit.Pair.viaRanks e.rank h l
  exact ⟨F,p,n,ind,y,charge94 e p (by omega)⟩

end
end MC.Cut.Strip.Fold.Triad
