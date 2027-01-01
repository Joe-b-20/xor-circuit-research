import ProjectionCertificate
import No035
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
variable {F : Plan}

theorem link12 (p : Valid F) {i j : Nat} (m : i ∈ [2,5,6,7]) (r : prev i = j)
    (s : j ∈ positions) : 12 ≤ blockCost F i + Joint.paid F.root j := by
  have q := (linkCost p m).2.1
  rw [r] at q
  have u : gain F j ≤ Joint.paid F.root j := (charge p s).1
  omega

theorem pair56 (p : Valid F) :
    22 + (if Joint.paid F.root 4 = 0 then 0 else 1) ≤ blockCost F 5 + blockCost F 6 + Joint.paid F.root 4 := by
  obtain ⟨l,u,b⟩ := linkCost p (i:=5) (by decide)
  obtain ⟨m,v,_⟩ := linkCost p (i:=6) (by decide)
  rw [show prev 5 = 4 by decide] at u b
  rw [show prev 6 = 5 by decide] at v
  have a : gain F 4 ≤ Joint.paid F.root 4 := (charge p (i:=4) (by decide)).1
  have c : gain F 4 = 2 → 3 ≤ Joint.paid F.root 4 := fun h =>
    (charge p (i:=4) (by decide)).2.1 ((gainBound p (i:=4) (by decide)).2.2.1.mp h)
  have y := (gainBound p (i:=4) (by decide)).2.1
  have z := (gainBound p (i:=5) (by decide)).2.1
  by_cases k : Joint.paid F.root 4 = 0
  · rw [if_pos k];omega
  rw [if_neg k]
  by_cases h : gain F 5 = 2
  · have t := b ((gainBound p (i:=5) (by decide)).2.2.1.mp h)
    have e : cost (W F 4) ≤ Joint.paid F.root 4 := entryPrice p.fr (i:=4) (by decide)
    obtain ⟨q,_,_,_,r,_⟩ := stagePoints F 4
    omega
  omega

theorem pair67 (p : Valid F) :
    22 + (if Joint.paid F.root 5 = 0 then 0 else 1) ≤ blockCost F 6 + blockCost F 7 + Joint.paid F.root 5 := by
  obtain ⟨l,u,b⟩ := linkCost p (i:=6) (by decide)
  obtain ⟨m,v,_⟩ := linkCost p (i:=7) (by decide)
  rw [show prev 6 = 5 by decide] at u b
  rw [show prev 7 = 6 by decide] at v
  have a : gain F 5 ≤ Joint.paid F.root 5 := (charge p (i:=5) (by decide)).1
  have c : gain F 5 = 2 → 3 ≤ Joint.paid F.root 5 := fun h =>
    (charge p (i:=5) (by decide)).2.1 ((gainBound p (i:=5) (by decide)).2.2.1.mp h)
  have y := (gainBound p (i:=5) (by decide)).2.1
  have z := (gainBound p (i:=6) (by decide)).2.1
  by_cases k : Joint.paid F.root 5 = 0
  · rw [if_pos k];omega
  rw [if_neg k]
  by_cases h : gain F 6 = 2
  · have t := b ((gainBound p (i:=6) (by decide)).2.2.1.mp h)
    have e : cost (W F 5) ≤ Joint.paid F.root 5 := entryPrice p.fr (i:=5) (by decide)
    obtain ⟨q,_,_,_,r,_⟩ := stagePoints F 5
    omega
  omega

end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open LastPressure


theorem price035 (p : Routes.Valid F) (c : Clean F [2,6,7]) :
    64 + Joint.paid F 4 + (if Joint.paid F 5 = 0 then 0 else 1) + Fifth.fees F + (Fifth.outside F).length ≤ F.length := by
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.link12 v (i:=2) (j:=1) (by decide) (by decide) (by decide)
  have b := Bundle.Stage.pair67 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  have x2 := w 2 (by decide)
  have x6 := w 6 (by decide)
  have x7 := w 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x2 x6 x7
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a b
  have q := FifthBudget.limit p (by decide) (by decide) c 5 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have := joint26 p
  unfold FifthBudget.pressure FifthBudget.spareCount at q
  unfold Fifth.fees Fifth.outside
  omega

theorem price036 (p : Routes.Valid F) (c : Clean F [2,5,7]) :
    77 + spareCount F [2,5,7] 6 ≤ F.length := by
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.link12 v (i:=2) (j:=1) (by decide) (by decide) (by decide)
  have b := Bundle.Stage.link12 v (i:=5) (j:=4) (by decide) (by decide) (by decide)
  have g := Bundle.Stage.link12 v (i:=7) (j:=6) (by decide) (by decide) (by decide)
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  have x2 := w 2 (by decide)
  have x5 := w 5 (by decide)
  have x7 := w 7 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x2 x5 x7
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a b g
  have q := LastPressure.limit p (by decide) (by decide) c 6 (by decide) (by decide)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at q
  have := joint37 p
  omega

theorem price037 (p : Routes.Valid F) (c : Clean F [2,5,6]) :
    78 + (if Joint.paid F 7 = 0 then 0 else 1) + (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.link12 v (i:=2) (j:=1) (by decide) (by decide) (by decide)
  have b := Bundle.Stage.pair56 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  have x2 := w 2 (by decide)
  have x5 := w 5 (by decide)
  have x6 := w 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x2 x5 x6
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a b
  have q := Seventh.physicalBound p c
  by_cases k : Joint.paid F 7 = 0
  · have := joint44 p
    rw [if_pos k]
    omega
  have := joint45 p (by omega)
  rw [if_neg k]
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap

namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim
theorem tail035 (p : Routes.Valid F) (c : Clean F [2,6,7]) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro l
  have w := TwoGap.price035 p c
  have v : 11 ≤ fees F := Six.eleven p
  have no : fees F = 11 → ∀ a, ¬noise F a := by
    intro k a r
    obtain ⟨x,m,j,q,_⟩ := r
    exact q (Six.avoidsFive p (Nat.le_of_eq k) m j)
  have alt {a : Mask} := alternatives (a:=a) p c (by omega) (by omega)
  obtain ⟨a,ma,b,mb,ne,ha,hb,hd⟩ := twoHoles p (by omega)
  by_cases z : (outside F).length = 0
  · have e : ∀ a, ¬useOne F a := by
      rintro i ⟨g,u,_⟩
      have := List.length_pos_of_mem u;omega
    obtain ⟨x,i,j,r,f⟩ := (alt ma ha).resolve_right (e a)
    obtain ⟨y,k,n,o,g⟩ := (alt mb hb).resolve_right (e b)
    have eq := lineFive p (show fees F ≤ 12 by omega) i j k n r o
    have d := f.symm.trans (eq.trans g)
    have := cases5 ma
    have := cases5 mb
    unfold stripe at d;bv_decide
  obtain ⟨g,i,r,y,d,f,e⟩ := (alt ma ha).resolve_left (no (by omega) a)
  obtain ⟨j,k,_,x,q,t',e'⟩ := (alt mb hb).resolve_left (no (by omega) b)
  have eq := uniqueOne (G:=outside F) (by omega) i k
  subst j
  by_cases m : y = b
  · rw [m] at f
    have ex : x ≠ a := by intro eq;rw [eq] at t';omega
    have hd' : hole F (b ^^^ a) := by rw [BitVec.xor_comm];exact hd
    exact twoUse mb ma (Ne.symm ne) e' e ex r hd' q d
  exact twoUse ma mb ne e e' m r hd d q
#print axioms tail035
#print axioms TwoGap.price036
#print axioms TwoGap.price037
end
end MC.Cut.Strip.Fold.Triad.Fifth
