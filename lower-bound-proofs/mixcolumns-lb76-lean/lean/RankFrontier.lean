import JointResult78
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

open Fold.Bridge
/-- The entire second alternative in Bridge.ranks, with exactly
the original definition of PairCase. -/
theorem pairCase78 (p : Valid F) (h : PairCase F) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨X,Y,w,a,b,_,u,s,v,k,_,e,_⟩ := h
  by_cases n : w=7
  · subst w
    have c : Band F 7 := by
      intro g m t z d o
      have f := fromOmit p m t d o
      rcases k _ f with eq|eq|eq|eq
      · exact (f.1 eq).elim
      · exact eq.symm ▸ u
      · exact eq.symm ▸ v
      unfold localTo at u v ⊢;bv_decide
    have := band78 p c;omega
  have sep : X ^^^ Y ∉ stage F := by
    have y := apart s (by decide : 7 ∈ positions) n
    have nx := a.1;have ny := b.1
    unfold localTo at u v
    intro q
    have nz : nib 7 (X ^^^ Y) ≠ 0 := by
      intro r
      have o := extract 7 (by decide) (X ^^^ Y) 0 (r.trans (nib0 _).symm)
      bv_decide
    have d := (stageInfo p.fr).2.2.1 _ q 7 (by decide) nz
    unfold localTo at d; bv_decide
  have two (z : Mask) (f : Foreign F z) : z=X ∨ z=Y := by
    rcases k _ f with eq|eq|eq|eq
    · exact (f.1 eq).elim
    · exact .inl eq
    · exact .inr eq
    exact (sep (eq ▸ present p f)).elim
  have d : ¬dot15 (nib 7 X) := (e n).2 (by omega)
  have := mixed78 p a b u s n v d two
  omega

/-- A standalone conclusion for arbitrary programs, with no external hypotheses. -/
theorem reduced77 (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ ¬PairCase F ∧
      ∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a) := by
  obtain ⟨F,w,f,u⟩ := prune_computes h
  have p : Valid F := ⟨w,f⟩
  exact ⟨F,p,u,fun d => by have := pairCase78 p d;omega,outside77 p (by omega)⟩

/-- The hypothesis here is exactly the public statement of Bridge.ranks.
The standalone project does not import that earlier proof. -/
theorem viaRanks
    (previous : ∀ {K : List Gate}, Valid K → K.length ≤ 79 → Independent3 K ∨ PairCase K)
    (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ Independent3 F ∧
      ∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a) := by
  obtain ⟨F,p,n,b,o⟩ := reduced77 h l
  exact ⟨F,p,n,(previous p (by omega)).resolve_right b,o⟩


end
end MC.Cut.Strip.RankEdit.Pair
