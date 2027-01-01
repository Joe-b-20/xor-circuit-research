import AllTen
import OneExit
import AnyRouting
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open LastPressure

theorem floor035 (p : Valid F) (h : Saturated F) (b : affected F ⊆ [0,3,5]) :
    78 + spareCount F [2, 6, 7] 5 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k := (Bundle.Stage.lastFloor v (by omega)).2.1
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have c := cleanOf F (by decide : [2, 6, 7] ⊆ positions) b (by decide)
  have q := LastPressure.limit p (by decide) (by decide) c 5 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have u := e 2 (by decide)
  have w := e 6 (by decide)
  have y := e 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have := joint37 p
  omega

theorem floor036 (p : Valid F) (h : Saturated F) (b : affected F ⊆ [0,3,6]) :
    79 + spareCount F [2, 5, 7] 6 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k := Bundle.Stage.floor036 v (by omega)
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have c := cleanOf F (by decide : [2, 5, 7] ⊆ positions) b (by decide)
  have q := LastPressure.limit p (by decide) (by decide) c 6 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have u := e 2 (by decide)
  have w := e 5 (by decide)
  have y := e 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have := joint37 p
  omega

theorem floor037 (p : Valid F) (h : Saturated F) (b : affected F ⊆ [0,3,7]) :
    78 + spareCount F [2, 5, 6] 7 ≤ F.length := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k := (Bundle.Stage.lastFloor v (by omega)).2.2
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have c := cleanOf F (by decide : [2, 5, 6] ⊆ positions) b (by decide)
  have q := LastPressure.limit p (by decide) (by decide) c 7 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have u := e 2 (by decide)
  have w := e 5 (by decide)
  have y := e 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u w y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have := joint37 p
  omega

def fiveSets : List (List Nat) := [[0,2,3],[0,5,6],[0,5,7],[0,6,7],[3,6,7]]

theorem narrowFive (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 95) :
    (branchBlocks F).length = 1 ∧ Saturated F ∧ matchesSet (affected F) fiveSets ∧
      (affected F = [0,2,3] → branchBlocks F = [2]) := by
  have low := jointTen p
  rcases (edge95 p l c).2.2 with ⟨d,h,⟨A,m,b,u⟩⟩ | st
  · have tab : ∀ a ∈ eightSets, ¬ a ⊆ [0,3,5] → ¬ a ⊆ [0,3,6] →
        ¬ a ⊆ [0,3,7] → a ∈ fiveSets := by native_decide
    have s := tab A m (fun t => by have := floor035 p h (b.trans t);omega)
      (fun t => by have := floor036 p h (b.trans t);omega)
      (fun t => by have := floor037 p h (b.trans t);omega)
    refine ⟨d,h,⟨A,s,b,u⟩,?_⟩
    intro e
    have r : 2 ∈ branchBlocks F := by
      apply Classical.byContradiction;intro z
      have := TwoHoles.unbranchedNine p l c e z
      omega
    obtain ⟨i,v⟩ := List.length_eq_one_iff.mp d
    rw [v] at r ⊢
    exact congrArg (fun k => [k]) (List.mem_singleton.mp r).symm
  have := TwoHoles.straightNine p l c st.2.1
  omega

theorem anyRoute (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (m : 2 ∈ affected F) : 2 ∈ branchBlocks F := by
  apply Classical.byContradiction;intro n
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have := TwoHoles.arbitraryUnbranched p c m n
  have := jointTen p
  omega

theorem all96 (p : Valid F) (l : F.length ≤ 76) :
    96 ≤ routedCost F ∧ 20 + Routes.absent F ≤ Routes.repeats F := by
  have z := Drop.charge95all p (by omega)
  have ne : routedCost F ≠ 95 := by
    intro e
    have h := (at95 p l e).2.2.2.2.1
    obtain ⟨⟨A,m,b,u⟩,_⟩ := fourAt95 p l e
    simp [fourSets] at m
    rcases m with rfl|rfl|rfl|rfl
    · have := nine p l h b;have := jointTen p;omega
    · have := floor035 p h b;omega
    · have := floor036 p h b;omega
    have := floor037 p h b;omega
  have := Routes.balance F
  omega
end
end MC.Cut.Strip.Fold.Triad.TwoGap
