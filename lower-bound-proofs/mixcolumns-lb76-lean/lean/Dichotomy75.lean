import SixCharge
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 5500000
set_option maxRecDepth 8000

def finalTest : Shape → Bool
  | ((s,t,x,r,y,w),q,l) =>
    !(possibleS false s x y q).isEmpty && !(possibleS true t r w l).isEmpty

def remaining75 := linked.filter finalTest

def fCase : Shape → Bool
  | ((s,_,x,_,y,_),q,_) => decide (s = 8 ∧ x = 29 ∧ q = 8 ∧ 0 ≤ y ∧ y ≤ 2)

def tCase : Shape → Bool
  | ((_,t,_,r,_,w),_,l) => decide (t = 7 ∧ r = 29 ∧ l = 7 ∧ 0 ≤ w ∧ w ≤ 1) &&
      !(possibleS true t r w l).contains 0

def selectCase (a b : Bool) :=
  remaining75.filter fun r => fCase r == a && tCase r == b

def extra75 := remaining75.filter fun z => slack z == 1
def splitSide (a b : Bool) := extra75.filter fun z =>
  Matching.possible 1 z == a && Matching.possible 0 z == b

theorem counts :
    remaining75.length = 217 ∧
    (remaining75.filter fun z => slack z == 0).length = 209 ∧ extra75.length = 8 ∧
    (selectCase true false).length = 136 ∧ (selectCase false true).length = 76 ∧
    (selectCase true true).length = 5 ∧
    (splitSide true false).length = 3 ∧ (splitSide false true).length = 2 ∧
    (splitSide true true).length = 3 ∧
    remaining75.all (fun z => fCase z || tCase z) = true := by native_decide

variable {F T gs : List Gate} {e a : Int}

theorem actualCounts (h : Stable F T e a) (n : F.length = 75) :
    (loaded false F).length ∈ possibleS false (score false F) (X F) (Y F) (absent false F).length ∧
    (loaded true T).length ∈ possibleS true (score true T) (X T) (Y T) (absent true T).length := by
  obtain ⟨_,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have z := (PrivateHelper.low h n).1
  have p := paid h n
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  exact ⟨sharpen h.forward ff n (by omega) (by omega),
    sharpen h.dual ft (h.sameLength.trans n) (by omega) (by omega)⟩

theorem required (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ remaining75 := by
  obtain ⟨f,b⟩ := actualCounts h n
  refine List.mem_filter.mpr ⟨narrow h n,?_⟩
  simp only [finalTest,shape,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun e => List.ne_nil_of_mem f (List.isEmpty_iff.mp e),
    fun e => List.ne_nil_of_mem b (List.isEmpty_iff.mp e)⟩

def ForwardCase (F : List Gate) :=
  X F = 29 ∧ (absent false F).length = 8 ∧ HH false F = 0 ∧
  0 ≤ Y F ∧ Y F ≤ 2 ∧ ((helpers false F).length : Int) = 14 - Y F ∧
  ((listed false F).length : Int) = 21 + Y F

def TransposeCase (T : List Gate) :=
  X T = 29 ∧ (absent true T).length = 7 ∧ HH true T = 0 ∧
  0 ≤ Y T ∧ Y T ≤ 1 ∧ ((helpers true T).length : Int) = 14 - Y T ∧
  ((listed true T).length : Int) = 22 + Y T ∧ 1 ≤ (loaded true T).length

/-- A shortest 75-gate pair must exhibit at least one of five combinations
of orientation and even-even count. In that orientation there are no
helper-helper equations, and there are exactly 29 odd-odd gates. -/
theorem cases75 (h : Stable F T e a) (n : F.length = 75) : ForwardCase F ∨ TransposeCase T := by
  have z := List.all_eq_true.mp counts.2.2.2.2.2.2.2.2.2 _ (required h n)
  simp only [Bool.or_eq_true,fCase,tCase,shape,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Bool.eq_false_iff] at z
  rcases z with f|⟨t,m⟩
  · left
    have ff := freshLeast h.forward h.minimum
    have u := labelCounts h.forward.1 ff false
    have v := helpCount h.forward ff
    unfold ForwardCase;omega
  right
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have u := labelCounts h.dual.1 ft true
  have v := helpCount h.dual ft
  have k := h.sameLength.trans n
  have c := (actualCounts h n).2
  have pos : (loaded true T).length ≠ 0 := by
    intro zero
    rw [zero] at c
    exact m (List.contains_iff_mem.mpr c)
  unfold TransposeCase;omega

theorem unrestricted (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ remaining75 ∧
      (ForwardCase F ∨ TransposeCase T) ∧ Matching.Matched F T ∧
      Matching.possible (overflowAt false F) (shape F T) = true := by
  obtain ⟨F,T,e,a,h,l,_,u⟩ := linked75 hc n
  exact ⟨F,T,e,a,h,l,required h l,cases75 h l,u⟩
#print axioms MC.Lane.counts
#print axioms MC.Lane.cases75
#print axioms MC.Lane.unrestricted
end MC.Lane
