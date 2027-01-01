import Pressure75
import WireCharges
namespace MC.Reverse.G75
open MC.Short MC.Sharing
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

def rankOK (t : Bool) (s : Int) (q : Nat) :=
  decide ((Innovations.width t : Int) ≤ (Mark.limit t-1 : Nat)*(q : Int) + Mark.amount q + (s-q))

theorem rankNecessary {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    rankOK t (score t gs) (absent t gs).length = true := by
  have a := Lift.missingRank ok
  have b := (labelCounts ok.1 fr t).2
  dsimp only at a
  unfold HH at b
  have c := Int.ofNat_le.mpr a
  simp only [Int.natCast_add,Int.natCast_mul] at c
  unfold rankOK
  apply decide_eq_true
  omega

def accepted : Shape → Bool
  | ((s,t,_,_,_,_),q,l) => rankOK false s q && rankOK true t l
def remaining := survivors.filter accepted
def layer (k : Int) := remaining.filter fun p => decide (slack p = k)
def sparse : Shape → Bool
  | ((s,_,_,_,_,_),q,_) => decide (0 < q ∧ (q = 1 → s = 10) ∧ (q = 2 → 7 ≤ s))

theorem size : remaining.length = 7915 ∧ (layer 0).length = 6107 ∧
    (layer 1).length = 1567 ∧ (layer 2).length = 229 ∧ (layer 3).length = 12 ∧
    remaining.all sparse = true := by native_decide

variable {F T gs : List Gate} {e a : Int}
theorem requiredShape (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ remaining := by
  have f := rankNecessary h.forward (freshLeast h.forward h.minimum)
  have g := rankNecessary h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))
  exact List.mem_filter.mpr ⟨contained h n,(Bool.and_eq_true _ _).mpr ⟨f,g⟩⟩

/-- The remaining cases are necessary joint count profiles. No converse is claimed. -/
theorem frontier (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ remaining ∧
      0 < (absent false F).length ∧
      ((absent false F).length = 1 → score false F = 10) ∧
      ((absent false F).length = 2 → 7 ≤ score false F) ∧
      ((overflowAt false F : Int) + overflowAt true T ≤ slack (shape F T)) ∧
      slack (shape F T) ≤ 3 ∧
      (busy F (core false)).length + (busy T (core true)).length ≤ 3 ∧
      (∀ x ∈ core false, degreeAt F x ≤ 5) ∧
      (∀ x ∈ core true, degreeAt T x ≤ 5) ∧
      (overflowAt false F + overflowAt true T ≤ 2 ∨
        (shape F T ∈ layer 3 ∧ tight (shape F T) = true)) := by
  obtain ⟨F,T,e,a,h,l,i,_,b,df,dt,r⟩ := lowOverflow hc n
  have js := requiredShape h l
  have p := List.all_eq_true.mp size.2.2.2.2.2 _ js
  simp only [shape,sparse,decide_eq_true_eq] at p
  have c : slack (shape F T) ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp distribution.2.2.2.2 _ i)
  refine ⟨F,T,e,a,h,l,js,p.1,p.2.1,p.2.2,paid h l,c,b,df,dt,?_⟩
  rcases r with u|⟨j,k⟩
  · exact .inl u
  have v : 3 ≤ slack (shape F T) := of_decide_eq_true (List.mem_filter.mp j).2
  exact .inr ⟨List.mem_filter.mpr ⟨js,decide_eq_true (by omega)⟩,k⟩

#print axioms MC.Reverse.G75.size
#print axioms MC.Reverse.G75.frontier
end MC.Reverse.G75
