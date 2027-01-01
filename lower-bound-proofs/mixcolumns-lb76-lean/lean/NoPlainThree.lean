import BaseThree
namespace MC.Cut.Strip.Fold.Triad.Core.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Bridge
open Drop Replay
open Bundle.Stage
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {P : Bundle.Plan}

open Drop Replay

theorem poor (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (y : (branchBlocks F).length = 0) : ¬ Rich F := by
  intro rich
  have e := history94
  have plain (j) (m : j ∈ affected F) : ∃ t X, Fold.Band F j t X ∧ ¬Forked F j := by
    have no : ¬(¬Single F (atBlock j) ∨ Forked F j) := by
      intro v
      have g : j ∈ branchBlocks F := List.mem_filter.mpr ⟨m,decide_eq_true v⟩
      have := List.length_pos_of_mem g;omega
    obtain ⟨_,d,X,mx,nx,w⟩ := e.series p j no
    obtain ⟨t,a,b⟩ := laneStage p mx nx
    exact ⟨t,X,⟨a,b,mx,nx,d,w⟩,fun h => no (.inr h)⟩
  have list : ∃ r s k, affected F = [r,s,k] := by
    match h : affected F with
    | [r,s,k] => exact ⟨r,s,k,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp [h] at n
  obtain ⟨r,s,k,a⟩ := list
  obtain ⟨t,X,bx,fx⟩ := plain r (by simp [a])
  obtain ⟨u,Y,byy,fy⟩ := plain s (by simp [a])
  obtain ⟨v,Z,bz,fz⟩ := plain k (by simp [a])
  have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
  simp [a] at nd
  have ind := (e.rank p (by omega)).resolve_right
    (fun bad => by have := RankEdit.Pair.pairCase78 p bad;omega)
  have q : Frame F r s k t u v X Y Z :=
    ⟨p,rich,ind,nd.1.1,nd.2,Ne.symm nd.1.2,bx,byy,bz,fx,fy,fz,
      fun j _ m => by simpa [a] using e.affectedOf p m⟩
  have := (q.special e.cost (by omega)).1;omega

theorem no356cheap (p : Valid F) (l : F.length ≤ 76) (a : P.root = F) (v : Bundle.Valid P)
    (e : Compare F P) (t : Bundle.totalCost P ≤ 89) (s : affected F = [3,5,6]) : False := by
  have lft := (independent v).1
  have sum := flowSum v
  have mid := (midCost v).1
  have x := (linkCost v (i:=5) (by decide)).1
  have y : 12 ≤ blockCost P 6 + gain P 5 := (linkCost v (i:=6) (by decide)).2.1
  have z : 12 ≤ blockCost P 7 + gain P 6 := (linkCost v (i:=7) (by decide)).2.1
  have c5 : gain P 5 ≤ Joint.paid P.root 5 := (charge v (i:=5) (by decide)).1
  have c6 : gain P 6 ≤ Joint.paid P.root 6 := (charge v (i:=6) (by decide)).1
  have c : 45 ≤ blockCost P 0 + blockCost P 2 + blockCost P 7 + Joint.paid P.root 5 + Joint.paid P.root 6 := by
    by_cases g : gain P 6 = 2
    · have := (charge v (i:=6) (by decide)).2.1 ((gainBound v (i:=6) (by decide)).2.2.1.mp g)
      have := (linkCost v (i:=7) (by decide)).1
      omega
    have := (gainBound v (i:=6) (by decide)).2.1
    omega
  have := cut356 p a v e (by rw [s];decide) c
  omega

theorem noPoor (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (b : ¬[0,3] ⊆ affected F) (r : routedCost F ≤ 96) (bad : ¬ Rich F) : False := by
  obtain ⟨P,a,v,e,c,_⟩ := compared p
  have one : Bundle.W P 1 = 0 := by
    unfold Bundle.W
    rw [a]
    exact Bridge.missing p (by decide) (fun h => bad ⟨1,.inl rfl,h⟩)
  have two : Bundle.W P 2 = 0 := by
    unfold Bundle.W
    rw [a]
    exact Bridge.missing p (by decide) (fun h => bad ⟨2,.inr rfl,h⟩)
  have g1 := (gainBound v (i:=1) (by decide)).2.2.2.mpr (.inr one)
  have g2 := (gainBound v (i:=2) (by decide)).2.2.2.mpr (.inr two)
  have u : 12 ≤ blockCost P 2 + gain P 1 := (linkCost v (i:=2) (by decide)).2.1
  obtain ⟨m,d,h⟩ := midCost v
  obtain ⟨h0,_,h7⟩ := headCost v
  have sum := flowSum v
  have x := (linkCost v (i:=5) (by decide)).1
  have y := (linkCost v (i:=6) (by decide)).1
  have z := (linkCost v (i:=7) (by decide)).1
  have high : 3 ≤ Joint.paid P.root 7 := by
    apply Nat.le_of_not_gt;intro w
    have nf : ¬Zones.feeds (Bundle.W P 7) := fun k => by have := (charge v (i:=7) (by decide)).2.1 k;omega
    have lt : late P 7 = 0 := by
      apply Classical.byContradiction;intro s
      have := (stepCharge v (i:=7) (by decide)).1 s;omega
    have := h nf lt
    unfold Bundle.Stage.allowance at h7
    split at h7 <;> first | omega | split at h7 <;> omega
  have t : 12 ≤ blockCost P 7 + gain P 6 := (linkCost v (i:=7) (by decide)).2.1
  have q : gain P 6 ≤ Joint.paid P.root 6 := (charge v (i:=6) (by decide)).1
  rcases five p l n b with s|s|s|s|s
  · rw [a] at high
    have := paid027 p (by rw [s];decide) (by omega);omega
  · have := cut057 p a v e (by rw [s];decide) (by omega) (by omega);omega
  · have := cut067 p a v e (by rw [s];decide) (by omega);omega
  · have := cut356 p a v e (by rw [s];decide) (by omega);omega
  have := cut367 p a v e (by rw [s];decide) (by omega) (by omega);omega

theorem oneBranch (p : Valid F) (l : F.length ≤ 76) (n : (affected F).length = 3)
    (b : ¬[0,3] ⊆ affected F) (r : routedCost F ≤ 96) : (branchBlocks F).length = 1 ∧ Rich F := by
  have rich : Rich F := by
    apply Classical.byContradiction
    exact noPoor p l n b r
  have t := Trail.pressure p
  have z : (branchBlocks F).length ≠ 0 := fun h => poor p l n h rich
  by_cases g : (branchBlocks F).length = 1
  · exact ⟨g,rich⟩
  exact (noThreeSaturated p l n (equalityCase p (by omega))).elim

end
end MC.Cut.Strip.Fold.Triad.Core.Three
