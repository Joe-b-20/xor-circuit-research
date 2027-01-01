import Frontier75
import BoundaryLoad
namespace MC.Reverse.G75
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000

def slack : Shape → Int
  | ((s,t,x,r,_,_),_,_) => x+r-42-s-t

def tight : Shape → Bool
  | ((s,t,x,r,y,w),q,l) =>
    decide (7 ≤ s ∧ s ≤ 8 ∧ 6 ≤ t ∧ t ≤ 7 ∧ 29 ≤ x ∧ 29 ≤ r ∧
      y ≤ 1 ∧ w ≤ 2 ∧ 7 ≤ q ∧ q ≤ 8 ∧ (q : Int) = s ∧ x = 22+s ∧ 5 ≤ l ∧ l ≤ 7)

def atLeast (k : Int) := survivors.filter fun p => decide (k ≤ slack p)

theorem distribution :
    (atLeast 1).length = 2143 ∧ (atLeast 2).length = 257 ∧
    (atLeast 3).length = 12 ∧ (atLeast 3).all tight = true ∧
    survivors.all (fun p => decide (slack p ≤ 3)) = true := by native_decide

variable {F T gs : List Gate} {e a : Int} {t : Bool}

theorem paid (h : Stable F T e a) (n : F.length = 75) :
    ((overflowAt false F : Int) + overflowAt true T) ≤ slack (shape F T) := by
  have p := h.fPay (busy F (core false)).contains
  have q := h.tPay (busy T (core true)).contains
  rw [(pressureReading h.forward (freshLeast h.forward h.minimum)).1] at p
  rw [(pressureReading h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))).1] at q
  simp only [shape,slack]
  omega

theorem spillBound (L : Word) (x : Mask) (m : x ∈ L) : spill gs x ≤ (L.map (spill gs)).sum := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp m with rfl|i
    · omega
    have := ih i
    omega

theorem highCase (h : Stable F T e a) (n : F.length = 75)
    (p : 3 ≤ overflowAt false F + overflowAt true T) :
    shape F T ∈ atLeast 3 ∧ tight (shape F T) = true := by
  have i := contained h n
  have r := paid h n
  have j : shape F T ∈ atLeast 3 := List.mem_filter.mpr ⟨i,decide_eq_true (by omega)⟩
  exact ⟨j,List.all_eq_true.mp distribution.2.2.2.1 _ j⟩

/-- Any 75-gate solution would have a simultaneous forward and transpose pair
with at most three boundary incidences over the allowance of two per signal. -/
theorem lowOverflow (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ survivors ∧
    overflowAt false F + overflowAt true T ≤ 3 ∧
    (busy F (core false)).length + (busy T (core true)).length ≤ 3 ∧
    (∀ x ∈ core false, degreeAt F x ≤ 5) ∧
    (∀ x ∈ core true, degreeAt T x ≤ 5) ∧
    (overflowAt false F + overflowAt true T ≤ 2 ∨
        (shape F T ∈ atLeast 3 ∧ tight (shape F T) = true)) := by
  obtain ⟨F,T,e,a,h,l,i,_⟩ := reduction hc n
  have c : slack (shape F T) ≤ 3 :=
    of_decide_eq_true (List.all_eq_true.mp distribution.2.2.2.2 _ i)
  have r := paid h l
  have hf := (pressureReading h.forward (freshLeast h.forward h.minimum)).2
  have ht := (pressureReading h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum))).2
  refine ⟨F,T,e,a,h,l,i,by omega,by omega,?_,?_,?_⟩
  · intro x m
    have b : spill F x ≤ overflowAt false F := spillBound _ x m
    unfold spill at b
    omega
  · intro x m
    have b : spill T x ≤ overflowAt true T := spillBound _ x m
    unfold spill at b
    omega
  by_cases p : 3 ≤ overflowAt false F + overflowAt true T
  · exact .inr (highCase h l p)
  exact .inl (by omega)

#print axioms MC.Reverse.G75.distribution
#print axioms MC.Reverse.G75.lowOverflow
end MC.Reverse.G75
