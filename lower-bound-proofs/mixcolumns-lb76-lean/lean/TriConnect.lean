import TriFinal
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

/-- Each field has the type of an earlier theorem, with all program parameters explicit. -/
structure Earlier : Prop where
  cost : ∀ {Q : Bundle.Plan}, Bundle.Valid Q → 88 ≤ Bundle.totalCost Q
  rank : ∀ {K : List Gate}, Valid K → K.length ≤ 79 → Independent3 K ∨ PairCase K
  affectedOf : ∀ {K : List Gate} {a : Spot} {r : Nat}, Valid K → a ∈ arrivals K r → r ∈ affected K
  arms : ∀ {K : List Gate} {r t : Nat} {X : Mask}, Fold.Band K r t X → Valid K →
    2 ≤ (chargedArms K X).length
  bound : ∀ {K : List Gate}, Valid K → K.length ≤ 78 → routedCost K ≤ 93 →
    routedCost K = 93 ∧ Rich K ∧ (affected K).length = 2 ∧ (branchBlocks K).length = 1 ∧
    ∃ r s, AtEdge K r s

theorem Earlier.apply93 (e : Earlier) (p : Valid F) (l : F.length ≤ 77) (c : routedCost F ≤ 93) :
    routedCost F = 93 ∧ ∃ r s t X, Cases F r s t X := by
  obtain ⟨v,rich,_,_,r,s,q,t,X,b,nf,d⟩ := e.bound p (by omega) c
  refine ⟨v,r,s,t,X,.inl rich,fun _ _ m => q.cover _ (e.affectedOf p m),nf,b.pos,b.lane,b.st,
    b.count,b.imports,?_,?_⟩
  · have eq : buyers F X = chargedArms F X := by
      unfold buyers chargedArms;congr 1;funext g
      apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq,decide_eq_true_eq];rfl
    rw [eq];exact e.arms b p
  rcases d with h|h|⟨y,u,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  exact .inr (.inr ⟨_,u.st,u.imports⟩)

theorem through93 (e : Earlier) (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
      (94 ≤ routedCost F ∨ (routedCost F = 93 ∧ Remaining F)) := by
  obtain ⟨F,p,n,ind,y⟩ := RankEdit.Pair.viaRanks e.rank h l
  refine ⟨F,p,n,ind,y,?_⟩
  by_cases z : routedCost F ≤ 93
  · obtain ⟨v,r,s,t,X,k⟩ := e.apply93 p (by omega) z
    exact .inr ⟨v,narrowed e.cost p ind k (by omega)⟩
  exact .inl (by omega)

end Triad
end
end MC.Cut.Strip.Fold
