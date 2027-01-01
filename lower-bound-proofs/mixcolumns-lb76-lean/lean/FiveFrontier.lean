import FiveRates
import Reduction75
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 1024

def both : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => passCounts false s x y q && passCounts true t r w l

def reduced := remaining.filter both
def tier (k : Int) := reduced.filter fun p => decide (slack p = k)
def lone : Shape := ((8,6,30,29,0,1),8,6)

theorem count : reduced.length = 4288 ∧ (tier 0).length = 3690 ∧
    (tier 1).length = 553 ∧ (tier 2).length = 44 ∧ tier 3 = [lone] := by native_decide

variable {F T gs : List Gate} {e a : Int}

theorem necessary (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ reduced := by
  obtain ⟨_,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  refine List.mem_filter.mpr ⟨requiredShape h n,(Bool.and_eq_true _ _).mpr
    ⟨MC.Five.within h.forward ff n (by omega),
     MC.Five.within h.dual ft (h.sameLength.trans n) (by omega)⟩⟩

theorem frontier (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ reduced ∧
      ((overflowAt false F : Int) + overflowAt true T ≤ slack (shape F T)) ∧
      (slack (shape F T) ≤ 2 ∨ shape F T = lone) := by
  obtain ⟨F,T,e,a,h,l,_,_,_,_,r,v,_⟩ := G75.frontier hc n
  have m := necessary h l
  refine ⟨F,T,e,a,h,l,m,r,?_⟩
  by_cases j : slack (shape F T) ≤ 2
  · exact .inl j
  have k : shape F T ∈ tier 3 := List.mem_filter.mpr ⟨m,decide_eq_true (by omega)⟩
  rw [count.2.2.2.2] at k
  exact .inr (List.mem_singleton.mp k)

#print axioms MC.Five.count
#print axioms MC.Five.frontier
end MC.Five
