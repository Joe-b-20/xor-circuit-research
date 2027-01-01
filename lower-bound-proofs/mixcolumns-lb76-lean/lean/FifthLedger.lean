import FifthBudget
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open FifthBudget

def fees (F : List Gate) := (F.filter fun g => Six.feed g || Six.stray g).length
def outside (F : List Gate) := F.filter (spareGate F [2,6,7] 5)

theorem limit5 (p : Routes.Valid F) (h : Saturated F) (l : F.length ≤ 76)
    (c : Clean F [2,6,7]) :
    2 ≤ Joint.paid F 4 ∧ 11 ≤ fees F ∧ Joint.paid F 4 + fees F + (outside F).length ≤ 14 := by
  obtain ⟨P,a,v,t,e⟩ := h.1
  have k : 35 ≤ Bundle.Stage.blockCost P 2 + Bundle.Stage.blockCost P 6 +
      Bundle.Stage.blockCost P 7 + Joint.paid P.root 1 + Joint.paid P.root 5 ∧
      2 ≤ Joint.paid P.root 4 := by
    open Bundle.Stage in
      have u := (shape88 v (by omega)).seven_lo
      have b := (priceLeft v (by omega)).2.1
      have j : gain P 1 ≤ Joint.paid P.root 1 := (charge v (i:=1) (by decide)).1
      have m : 12 ≤ blockCost P 6 + gain P 5 := (linkCost v (i:=6) (by decide)).2.1
      obtain ⟨_,d,f,_⟩ := gainBound v (i:=5) (by decide)
      have g : gain P 5 = 2 → 3 ≤ Joint.paid P.root 5 :=
        fun y => (charge v (i:=5) (by decide)).2.1 (f.mp y)
      obtain ⟨_,_,z,w,_⟩ := paidFacts v (by omega)
      exact ⟨by omega,z⟩
  have z := (Bundle.Stage.balanced v (by omega)).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide,a] at z
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at z
  have u := e 2 (by decide)
  have x := e 6 (by decide)
  have y := e 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u x y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,a] at k
  have q := FifthBudget.limit p (by decide) (by decide) c 5 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have := Triple.sevenHelpers p
  have := Triple.sixteen p
  have := Triple.extraCost F
  unfold FifthBudget.pressure spareCount at q
  exact ⟨k.2,Six.eleven p,by unfold fees outside; omega⟩
end
end MC.Cut.Strip.Fold.Triad.Fifth
