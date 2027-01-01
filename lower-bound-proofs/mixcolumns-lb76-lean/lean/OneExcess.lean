import OwnerRates
import FiveFrontier
import Reduction75
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 1024

def both : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => passCounts false s x y q && passCounts true t r w l

def reduced := Five.reduced.filter both
def tier (k : Int) := reduced.filter fun p => decide (slack p = k)
def pattern : Shape → Bool
  | ((s,t,x,r,y,_),q,_) => decide (
      2 ≤ q ∧ q ≤ 9 ∧ s ≤ 9 ∧ 25 ≤ x ∧ x ≤ 29 ∧
      ((x-s = 20 ∧ r-t = 22) ∨ (x-s = 21 ∧ r-t = 21) ∨
       (x-s = 21 ∧ r-t = 22 ∧ 7 ≤ q ∧ 7 ≤ s ∧ s ≤ 8 ∧ y ≤ 2)))

theorem count : reduced.length = 2369 ∧ (tier 0).length = 2203 ∧
    (tier 1).length = 166 ∧ reduced.all pattern = true := by native_decide

variable {F T gs : List Gate} {e a : Int}

theorem necessary (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ reduced := by
  obtain ⟨_,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  refine List.mem_filter.mpr ⟨Five.necessary h n,(Bool.and_eq_true _ _).mpr
    ⟨MC.PrivateHelper.within h.forward ff n (by omega),
     MC.PrivateHelper.within h.dual ft (h.sameLength.trans n) (by omega)⟩⟩

theorem low (h : Stable F T e a) (n : F.length = 75) :
    slack (shape F T) ≤ 1 ∧
    (1 ≤ slack (shape F T) → 7 ≤ (absent false F).length ∧
      7 ≤ score false F ∧ score false F ≤ 8 ∧ Y F ≤ 2) := by
  have k := List.all_eq_true.mp count.2.2.2 _ (necessary h n)
  simp only [pattern,shape,slack,decide_eq_true_eq] at k ⊢
  omega

/-- Among the 128 boundary occurrences indexed by orientation and mask, at
most one signal can occur in three equations. All others occur at most twice.
The assertion applies to the pair supplied by reversal. -/
theorem frontier (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ reduced ∧
      ((overflowAt false F : Int) + overflowAt true T ≤ slack (shape F T)) ∧
      slack (shape F T) ≤ 1 ∧
      (busy F (core false)).length + (busy T (core true)).length ≤ 1 ∧
      (∀ x ∈ core false, degreeAt F x ≤ 3) ∧
      (∀ x ∈ core true, degreeAt T x ≤ 3) ∧
      (overflowAt false F + overflowAt true T = 0 ∨
        (shape F T ∈ tier 1 ∧ 7 ≤ (absent false F).length ∧
          7 ≤ score false F ∧ score false F ≤ 8 ∧ Y F ≤ 2)) := by
  obtain ⟨F,T,e,a,h,l,_⟩ := G75.frontier hc n
  have m := necessary h l
  obtain ⟨z,r⟩ := low h l
  have i := paid h l
  have hf := (pressureReading h.forward (freshLeast h.forward h.minimum)).2
  have ht := (pressureReading h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))).2
  refine ⟨F,T,e,a,h,l,m,i,z,by omega,?_,?_,?_⟩
  · intro x b
    have k : spill F x ≤ overflowAt false F := spillBound _ x b
    unfold spill at k
    omega
  · intro x b
    have k : spill T x ≤ overflowAt true T := spillBound _ x b
    unfold spill at k
    omega
  by_cases j : overflowAt false F + overflowAt true T = 0
  · exact .inl j
  exact .inr ⟨List.mem_filter.mpr ⟨m,decide_eq_true (by omega)⟩,r (by omega)⟩

#print axioms MC.PrivateHelper.count
#print axioms MC.PrivateHelper.frontier
end MC.PrivateHelper
