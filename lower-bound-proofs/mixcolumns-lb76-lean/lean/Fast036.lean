import StageUnique
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat}

theorem floor036parts (p : Valid F) (h : totalCost F ≤ 88) :
    25 ≤ blockCost F 2 + Joint.paid F.root 1 + blockCost F 7 + Joint.paid F.root 6 ∧
    13 ≤ blockCost F 5 + Joint.paid F.root 4 ∧
    (blockCost F 7 = 10 → 13 ≤ blockCost F 7 + Joint.paid F.root 6) := by
  have y := (shape88 p h).two_lo
  have b := (priceLeft p h).2.1
  have c : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have d : 12 ≤ blockCost F 5 + gain F 4 := (linkCost p (i:=5) (by decide)).2.1
  have e : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  obtain ⟨_,_,f,g⟩ := gainBound p (i:=4) (by decide)
  obtain ⟨_,_,i,j⟩ := gainBound p (i:=6) (by decide)
  have k := (shape88 p h).five_lo
  have l := (shape88 p h).seven_lo
  have q : gain F 4 = 2 → 3 ≤ Joint.paid F.root 4 :=
    fun m => (charge p (i:=4) (by decide)).2.1 (f.mp m)
  have r : gain F 6 = 2 → 3 ≤ Joint.paid F.root 6 :=
    fun m => (charge p (i:=6) (by decide)).2.1 (i.mp m)
  have s := (gainBound p (i:=4) (by decide)).2.1
  have t := (gainBound p (i:=6) (by decide)).2.1
  obtain ⟨_,_,m,_,o,_,_,_,a,w⟩ := paidFacts p h
  by_cases u : feeds (W F 7)
  · have := (a u).1;exact ⟨by omega,by omega,by omega⟩
  have := (w u).1;exact ⟨by omega,by omega,by omega⟩

theorem floor036 (p : Valid F) (h : totalCost F ≤ 88) :
    38 ≤ blockCost F 2 + blockCost F 5 + blockCost F 7 + Joint.paid F.root 1 +
        Joint.paid F.root 4 + Joint.paid F.root 6 := by
  obtain ⟨a,b,c⟩ := floor036parts p h;omega

theorem tight036 (p : Valid F) (h : totalCost F ≤ 88)
    (w : blockCost F 2 + blockCost F 5 + blockCost F 7 + Joint.paid F.root 1 +
        Joint.paid F.root 4 + Joint.paid F.root 6 ≤ 38) (m : 11 ≤ blockCost F 5) :
    blockCost F 2 = 11 ∧ blockCost F 5 = 11 ∧ blockCost F 7 = 10 ∧
      Joint.paid F.root 1 = 1 ∧ Joint.paid F.root 4 = 2 ∧ Joint.paid F.root 6 = 3 ∧
      toll F 5 + late F 5 = 1 := by
  obtain ⟨a,b,c⟩ := floor036parts p h
  have k := (priceLeft p h).2.1
  have d := (gainBound p (i:=1) (by decide)).2.2.1
  have g : gain F 1 = 2 → 3 ≤ Joint.paid F.root 1 :=
    fun m => (charge p (i:=1) (by decide)).2.1 (d.mp m)
  have y := (shape88 p h).two_lo
  have z := (shape88 p h).two_hi
  have s := (shape88 p h).right_eq
  have t := (shape88 p h).seven_lo
  have u := (shape88 p h).mid_lo
  have v := (shape88 p h).six_lo
  obtain ⟨i,_,j,_⟩ := paidFacts p h
  have f : Joint.paid F.root 4 = 2 := by omega
  have late4 : late F 4 = 0 := by
    apply Classical.byContradiction;intro neq
    have := (stepCharge p (i:=4) (by decide)).1 neq;omega
  have := (flowLinks p).2.1
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem tight036feed (p : Valid F) (h : totalCost F ≤ 88)
    (w : blockCost F 2 + blockCost F 5 + blockCost F 7 + Joint.paid F.root 1 +
        Joint.paid F.root 4 + Joint.paid F.root 6 ≤ 38) (m : 11 ≤ blockCost F 5) :
    Joint.paid F.root 6 = 3 ∧ feeds (W F 6) ∧ 2 ≤ X innerB (W F 5) := by
  obtain ⟨_,_,a,_,_,b,_⟩ := tight036 p h w m
  have g : 12 ≤ blockCost F 7 + gain F 6 := (linkCost p (i:=7) (by decide)).2.1
  obtain ⟨_,u,v,_⟩ := gainBound p (i:=6) (by decide)
  have z := v.mp (by omega)
  have k : 12 ≤ blockCost F 6 + X innerB (W F 5) := (linkCost p (i:=6) (by decide)).2.2 z
  have y := (shape88 p h).right_eq
  have t := (shape88 p h).mid_lo
  exact ⟨b,z,by omega⟩

theorem tight036no (p : Valid F) (h : totalCost F ≤ 88)
    (w : blockCost F 2 + blockCost F 5 + blockCost F 7 + Joint.paid F.root 1 +
        Joint.paid F.root 4 + Joint.paid F.root 6 ≤ 38) (m : 11 ≤ blockCost F 5) :
    (149 : Dict) ||| W F 5 ≠ W F 5 := by
  have v := (tight036feed p h w m).2.2
  have l := (tight036 p h w m).2.2.2.2.2.2
  have z : cost (W F 5) ≤ Joint.paid F.root 5 := entryPrice p.fr (by decide)
  have b : toll F 5 = Joint.paid F.root 5 -
      (L Kind.diag (W F 5) + L Kind.step (W F 5)) + delta F 5 := rfl
  have cap : cost (W F 5) ≤ L Kind.diag (W F 5) + 1 := by unfold late at l;omega
  exact (show ∀ d : Dict, 2 ≤ X innerB d → cost d ≤ L Kind.diag d + 1 →
    (149 : Dict) ||| d ≠ d by native_decide) _ v cap

theorem noPairs036 (p : Valid F) (h : totalCost F ≤ 88)
    (w : blockCost F 2 + blockCost F 5 + blockCost F 7 + Joint.paid F.root 1 +
        Joint.paid F.root 4 + Joint.paid F.root 6 ≤ 38) (m : 11 ≤ blockCost F 5)
    (a : ∀ x ∈ primary (col 6), x &&& stripe 5 ∈ stage F.root) : False := by
  apply tight036no p h w m
  let S := (primary (col 6)).map (fun x => MC.Cut.flag (nib 5 (x &&& stripe 5)))
  have full : ∀ y ∈ ([1,4,16,128] : List Dict), y ∈ S := by unfold S;native_decide
  have paid : ∀ y ∈ ([1,4,16,128] : List Dict), y ||| W F 5 = W F 5 := by
    intro y m;obtain ⟨x,b,rfl⟩ := List.mem_map.mp (full y m)
    exact booked 5 (a x b)
  exact (show ∀ d : Dict, (∀ y ∈ ([1,4,16,128] : List Dict), y ||| d = d) →
    (149 : Dict) ||| d = d by native_decide) _ paid

#print axioms noPairs036
end
end MC.Cut.Strip.Bundle.Stage
