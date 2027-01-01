import NoPlainThree
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}

theorem pair06 (p : Valid F) : 28 ≤ (F.filter (activePair 0 6)).length := by
  apply Nat.le_of_not_gt;intro s
  have sum : ∀ G : List Gate, G ⊆ F → (G.filter (Physical.active 0)).length +
      (G.filter (Physical.active 6)).length ≤ (G.filter (activePair 0 6)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro t
      obtain ⟨m,b⟩ := List.cons_subset.mp t
      have u := ih b
      have v := MaskBound.apart p MaskBound.cert06 (by native_decide) (by omega) g m
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases a : Physical.active 0 g <;> cases b : Physical.active 6 g <;>
        simp [activePair,a,b] at * <;> omega
  have := sum F (List.Subset.refl _)
  have := activeBound p (k:=0) (by decide)
  have := activeBound p (k:=6) (by decide)
  omega

theorem quietMid (v : Bundle.Valid P) (l : late P 7 = 0) : 36 ≤ blockCost P 3 + blockCost P 5 := by
  have m := flowMid v
  obtain ⟨q,r⟩ := midStep v
  obtain ⟨_,u,w,_⟩ := gainBound v (i:=4) (by decide)
  have a : 12 ≤ blockCost P 5 + gain P 4 := (linkCost v (i:=5) (by decide)).2.1
  have h := (midCost v).1
  by_cases t : gain P 4 = 2
  · by_cases y : Joint.margin P.root 4 + late P 4 = 0
    · have := r (freeNear v (i:=4) (by decide) (by decide) (by decide)
        (by omega) (by omega) (w.mp t)) l;omega
    omega
  omega

theorem quiet7 (v : Bundle.Valid P) (z : Joint.paid P.root 7 ≤ 2) :
    late P 7 = 0 ∧ ¬Zones.feeds (Bundle.W P 7) := by
  constructor
  · apply Classical.byContradiction;intro s
    have := (stepCharge v (i:=7) (by decide)).1 s;omega
  intro h;have := (charge v (i:=7) (by decide)).2.1 h;omega

theorem zero7 (v : Bundle.Valid P) (t : Bundle.totalCost P ≤ 89) (z : Joint.paid P.root 7 = 0) :
    Bundle.totalCost P = 89 ∧ blockCost P 0 = 23 ∧ blockCost P 2 = 10 ∧ 3 ≤ Joint.paid P.root 1 ∧
      3 ≤ Joint.paid P.root 2 ∧ blockCost P 7 = 10 ∧ 3 ≤ Joint.paid P.root 6 := by
  have u := (headCost v).2.2
  rw [Bundle.Stage.allowance,if_pos z] at u
  have x := (linkCost v (i:=2) (by decide)).1
  have sum := flowSum v
  obtain ⟨l,n⟩ := quiet7 v (by omega)
  have m := quietMid v l
  have y := (linkCost v (i:=6) (by decide)).1
  have w := (linkCost v (i:=7) (by decide)).1
  have ch (i : Nat) (s : i ∈ positions) (h : 2 ≤ gain P i) : 3 ≤ Joint.paid P.root i :=
    (charge v s).2.1 ((gainBound v s).2.2.1.mp (by have := (gainBound v s).2.1;omega))
  have a : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
  have b : 12 ≤ blockCost P 7 + gain P 6 := (linkCost v (i:=7) (by decide)).2.1
  have c1 := ch 1 (by decide) (by omega)
  have c6 := ch 6 (by decide) (by omega)
  have c2 := (charge v (i:=2) (by decide)).2.1 (highTailTight v z (by
    have j := flowMid v
    obtain ⟨_,e,f,_⟩ := flowLinks v
    unfold Bundle.Stage.throughSix
    omega))
  exact ⟨by omega,by omega,by omega,c1,c2,by omega,c6⟩

theorem no027cheap (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (sub : affected F ⊆ [0,2,7]) : False := by
  have z : Joint.paid P.root 7 = 0 := by
    rw [a]
    apply Classical.byContradiction;intro d
    have := paid027 p sub (by omega);omega
  have u := e 3 (by decide)
  have y := e 5 (by decide)
  have w := e 6 (by decide)
  have c2 := (zero7 v t z).2.2.2.2.1
  have j := quietMid v (quiet7 v (by omega)).1
  have h := (linkCost v (i:=6) (by decide)).1
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at j h
  rw [a] at k j h c2
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y w
  have s : [3,4,5,6] ⊆ positions := by decide
  have q := Physical.physicalFamily p s (by decide) (Physical.cleanOf F s sub (by decide)) (D:=[7])
    (by decide) (by native_decide) (by decide) 0 1 (by native_decide) (by native_decide)
  have d := Multi.adjacent p (i:=0) (by decide)
  rw [Multi.pair_eq,show Multi.requirement 0 = 25 by decide,show (0+1)%8=1 by decide] at d
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,
    if_neg (by decide : (1:Nat) ≠ 0),Nat.add_zero] at q
  omega

theorem no067cheap (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (sub : affected F ⊆ [0,6,7]) : False := by
  have b : 49 ≤ blockCost P 2 + blockCost P 3 + blockCost P 5 + Joint.paid P.root 1 + Joint.paid P.root 7 := by
    have x : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
    have h : gain P 1 ≤ Joint.paid P.root 1 := (charge v (i:=1) (by decide)).1
    by_cases z : Joint.paid P.root 7 ≤ 2
    · have := quietMid v (quiet7 v z).1
      by_cases y : Joint.paid P.root 7 = 0
      · obtain ⟨_,_,_,r,_⟩ := zero7 v t y
        have := (linkCost v (i:=2) (by decide)).1
        omega
      omega
    have := (midCost v).1
    have := (linkCost v (i:=5) (by decide)).1
    omega
  have k := Joint.paidSum v.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at k
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at k
  simp [blockCost,unitCost] at b
  rw [a] at k b

  have u := e (2) (by decide)
  have y := e (3) (by decide)
  have z := e (5) (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at u y z
  have s : [2,3,4,5] ⊆ positions := by decide
  have q := physicalFamily p s (by decide) (cleanOf F s sub (by decide)) (D:=[])
    (by decide) (by native_decide) (by decide) 0 6 (by native_decide) (by native_decide)
  have d := pair06 p
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_nil,
    if_neg (by decide : (6:Nat) ≠ 0),Nat.add_zero] at q
  omega
end
end MC.Cut.Strip.Fold.Triad.Core.Three
