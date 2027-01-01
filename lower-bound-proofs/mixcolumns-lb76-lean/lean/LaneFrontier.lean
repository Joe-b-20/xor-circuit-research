import LaneRates
import Split75
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def both : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => passCounts false s x y q && passCounts true t r w l

def reduced := PrivateHelper.reduced.filter both
def tier (k : Int) := reduced.filter fun p => decide (slack p = k)

theorem count : reduced.length = 1219 ∧ (tier 0).length = 1180 ∧
    (tier 1).length = 39 := by native_decide

variable {F T gs : List Gate} {e a : Int}

theorem necessary (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ reduced := by
  obtain ⟨_,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have z := (PrivateHelper.low h n).1
  have p := paid h n
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  refine List.mem_filter.mpr ⟨PrivateHelper.necessary h n,(Bool.and_eq_true _ _).mpr
    ⟨within h.forward ff n (by omega) (by omega),
     within h.dual ft (h.sameLength.trans n) (by omega) (by omega)⟩⟩

theorem frontier (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ reduced ∧
      Matching.Matched F T ∧ Matching.possible (overflowAt false F) (shape F T) = true := by
  obtain ⟨F,T,e,a,h,l,_⟩ := G75.frontier hc n
  exact ⟨F,T,e,a,h,l,necessary h l,Matching.classification h l,Matching.necessary h l⟩
#print axioms MC.Lane.count
#print axioms MC.Lane.frontier
end MC.Lane
