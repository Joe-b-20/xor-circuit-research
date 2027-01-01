import StageExact88

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section
open Classical

theorem secondGain (p : Valid F) (h : totalCost F ≤ 88) :
    1 ≤ gain F 2 ∧ (¬feeds (W F 7) → feeds (W F 2)) := by
  obtain ⟨_,n,l,_⟩ := tollShape p h
  obtain ⟨_,_,g,_⟩ := gainBound p (i:=2) (by decide)
  have k (d : 2 + late F 2 ≤ toll F 3) : feeds (W F 2) := by
    by_cases z : totalTail F + late F 7 = 0
    · have w : near F 4 := cheapTail p (by omega) (by unfold late at z;omega)
      have f := automatic p (by
        by_cases v : delta F 4 = 0
        · exact .inl v
        exact .inr ⟨by omega,w⟩)
      exact (mid p f).2.2 (.inr ⟨by unfold late at *;omega,by unfold late at *;omega⟩)
    have f := automatic p (.inl (by omega))
    exact (mid p f).2.2 (.inl (by unfold late at *;omega))
  constructor
  · have a := (ordinaryCost p (i:=3) (by decide) (by decide)).1
    rw [show prev 3 = 2 by decide,restPrice,if_pos (by decide)] at a
    change 2 + late F 2 ≤ toll F 3 + 0 + gain F 2 at a
    apply Nat.le_of_not_gt;intro b
    have := g.mpr (k (by omega));omega
  intro w
  have a : 3 + late F 2 ≤ toll F 3 + gain F 2 := sparseCost p w
  by_cases v : gain F 2 = 2
  · exact g.mp v
  have := (gainBound p (i:=2) (by decide)).2.1;exact k (by omega)

theorem cheapStripe (p : Valid F) (h : totalCost F ≤ 88) (m : i ∈ [2,5,6,7])
    (e : prev i = j) (k : j ∈ positions) (f : feeds (W F i)) :
    2 ≤ Joint.paid F.root j := by
  have s := shape88 p h
  have low : blockCost F i ≤ 11 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact s.two_hi
    · exact s.five_hi
    · exact s.six_hi
    exact s.seven_hi
  have q := (linkCost p m).2.2 f
  rw [e] at q
  obtain ⟨a,_,_,_,v,_⟩ := stagePoints F j
  have d : cost (W F j) ≤ Joint.paid F.root j := entryPrice p.fr k
  apply Nat.le_of_not_gt;intro c
  have := v (by omega);omega

theorem paidFacts (p : Valid F) (h : totalCost F ≤ 88) :
    1 ≤ Joint.paid F.root 1 ∧ 1 ≤ Joint.paid F.root 2 ∧
    2 ≤ Joint.paid F.root 4 ∧ 2 ≤ Joint.paid F.root 5 ∧
    1 ≤ Joint.paid F.root 6 ∧ 1 ≤ Joint.paid F.root 7 ∧
    5 ≤ Joint.paid F.root 1 + Joint.paid F.root 2 + Joint.paid F.root 7 ∧
    7 ≤ Joint.paid F.root 4 + Joint.paid F.root 5 + Joint.paid F.root 6 ∧
    (feeds (W F 7) → 2 ≤ Joint.paid F.root 6 ∧
      8 ≤ Joint.paid F.root 4 + Joint.paid F.root 5 + Joint.paid F.root 6) ∧
    (¬feeds (W F 7) → 3 ≤ Joint.paid F.root 1 ∧ 3 ≤ Joint.paid F.root 2) := by
  obtain ⟨a,b,c,d,e⟩ := paidGains p h
  obtain ⟨k,t⟩ := secondGain p h
  obtain ⟨s,_,m,g⟩ := priceLeft p h
  have pay (i : Nat) (z : i ∈ positions) :
      gain F i ≤ Joint.paid F.root i ∧ gain F i ≤ 2 ∧
      (gain F i = 2 → 3 ≤ Joint.paid F.root i) := by
    obtain ⟨u,v,_⟩ := charge p z
    obtain ⟨_,w,y,_⟩ := gainBound p z
    exact ⟨u,w,fun r => v (y.mp r)⟩
  have x1 := (pay 1 (by decide)).1
  have x2 := (pay 2 (by decide)).1
  obtain ⟨x4,y4,z4⟩ := pay 4 (by decide)
  obtain ⟨x5,y5,z5⟩ := pay 5 (by decide)
  obtain ⟨x6,y6,z6⟩ := pay 6 (by decide)
  have l4 : 2 ≤ Joint.paid F.root 4 := by
    by_cases w : gain F 4 = 2
    · have := z4 w;omega
    exact cheapStripe p h (i:=5) (by decide) (by decide) (by decide)
      ((gainBound p (i:=5) (by decide)).2.2.1.mp (by omega))
  have l5 : 2 ≤ Joint.paid F.root 5 := by
    by_cases w : gain F 5 = 2
    · have := z5 w;omega
    exact cheapStripe p h (i:=6) (by decide) (by decide) (by decide)
      ((gainBound p (i:=6) (by decide)).2.2.1.mp (by omega))
  have pairFloor : 7 ≤ Joint.paid F.root 4 + Joint.paid F.root 5 + Joint.paid F.root 6 ∧
      (2 ≤ Joint.paid F.root 6 →
         8 ≤ Joint.paid F.root 4 + Joint.paid F.root 5 + Joint.paid F.root 6) := by
    by_cases w : gain F 4 = 2
    · have := z4 w
      by_cases v : gain F 5 = 2
      · have := z5 v;exact ⟨by omega,by omega⟩
      have := z6 (by omega);exact ⟨by omega,by omega⟩
    have := z5 (by omega);have := z6 (by omega);exact ⟨by omega,by omega⟩
  refine ⟨by omega,by omega,l4,l5,by omega,g,by omega,pairFloor.1,?_,?_⟩
  · intro f
    have q := cheapStripe p h (i:=7) (j:=6) (by decide) (by decide) (by decide) f
    exact ⟨q,pairFloor.2 q⟩
  intro f
  have u := (charge p (i:=2) (by decide)).2.1 (t f)
  have y := (charge p (i:=1) (by decide)).2.1
  have v := (gainBound p (i:=1) (by decide)).2.1
  by_cases r : gain F 1 = 2
  · exact ⟨y ((gainBound p (i:=1) (by decide)).2.2.1.mp r),u⟩
  exact (f ((headCost p).2.1 (by omega)).1).elim

def activePaid (F : Plan) :=
  Joint.paid F.root 1 + Joint.paid F.root 2 + Joint.paid F.root 4 +
    Joint.paid F.root 5 + Joint.paid F.root 6 + Joint.paid F.root 7

theorem thirteen (p : Valid F) (h : totalCost F ≤ 88) :
    13 ≤ activePaid F ∧ activePaid F ≤ Joint.kept F.root ∧
    (¬feeds (W F 7) → 14 ≤ activePaid F) := by
  obtain ⟨_,_,_,_,_,k,a,b,c,d⟩ := paidFacts p h
  have m := (balanced p h).2.2.2
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at m
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at m
  unfold activePaid
  refine ⟨?_,by omega,?_⟩
  · by_cases f : feeds (W F 7)
    · have := (c f).2;omega
    obtain ⟨u,v⟩ := d f;omega
  intro n;obtain ⟨u,v⟩ := d n;omega

end
end MC.Cut.Strip.Bundle.Stage
