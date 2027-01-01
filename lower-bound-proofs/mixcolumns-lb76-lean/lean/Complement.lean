import MatchCount
import OneExcess
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 4000000

variable {F T gs : List Gate} {e a : Int}

def ordinary (F T : List Gate) (p : Mask × Mask) :=
  (degreeAt F p.1 = 1 ∧ degreeAt T p.2 = 2) ∨
  (degreeAt F p.1 = 2 ∧ degreeAt T p.2 = 1)

def exceptional (F T : List Gate) (p : Mask × Mask) :=
  (degreeAt F p.1 = 1 ∧ degreeAt T p.2 = 3) ∨
  (degreeAt F p.1 = 2 ∧ degreeAt T p.2 = 2) ∨
  (degreeAt F p.1 = 3 ∧ degreeAt T p.2 = 1)

theorem zeroSum (f : Mask × Mask → Nat) (L : Board) (v : (L.map f).sum = 0) :
    ∀ p ∈ L, f p = 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons,List.sum_cons] at v
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact ih (by omega) q m

theorem oneSum (f : Mask × Mask → Nat) (L : Board) (v : (L.map f).sum = 1) :
    ∃ p ∈ L, f p = 1 ∧ ∀ q ∈ L, q ≠ p → f q = 0 := by
  induction L with
  | nil => simp at v
  | cons p L ih =>
    rw [List.map_cons,List.sum_cons] at v
    by_cases k : f p = 1
    · refine ⟨p,List.mem_cons_self,k,?_⟩
      intro q m n
      exact zeroSum f L (by omega) q ((List.mem_cons.mp m).resolve_left n)
    obtain ⟨q,m,a,b⟩ := ih (by omega)
    refine ⟨q,List.mem_cons_of_mem _ m,a,?_⟩
    intro w i ne
    rcases List.mem_cons.mp i with rfl|i
    · omega
    exact b w i ne

def Complementary (F T : List Gate) :=
  (slack (shape F T) = 0 ∧ ∀ p ∈ boundaryPairs, ordinary F T p) ∨
  (slack (shape F T) = 1 ∧ ∃ p ∈ boundaryPairs, exceptional F T p ∧
    ∀ q ∈ boundaryPairs, q ≠ p → ordinary F T q)

theorem complementary (h : Stable F T e a) (n : F.length = 75) : Complementary F T := by
  have s := exactSlack h n
  have z := (PrivateHelper.low h n).1
  have regular (p) (m : p ∈ boundaryPairs) (k : lost F T p = 0) : ordinary F T p := by
    have := pairing h m
    unfold ordinary
    unfold lost jointDegree at k
    omega
  by_cases j : slack (shape F T) = 0
  · exact .inl ⟨j,fun p m => regular p m (zeroSum _ _ (by omega) p m)⟩
  obtain ⟨p,m,l,t⟩ := oneSum (lost F T) boundaryPairs (by omega)
  refine .inr ⟨by omega,p,m,?_,fun q i k => regular q i (t q i k)⟩
  have := pairing h m
  unfold exceptional
  unfold lost jointDegree at l
  omega

theorem frontier (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ PrivateHelper.reduced ∧
        Complementary F T := by
  obtain ⟨F,T,e,a,h,l,m,_⟩ := PrivateHelper.frontier hc n
  exact ⟨F,T,e,a,h,l,m,complementary h l⟩

#print axioms MC.Matching.frontier
end MC.Matching
