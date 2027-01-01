import RichPressure
import ThreeJoint
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

theorem shape95 {F : List Gate} (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    (affected F).length = 3 ∧ (branchBlocks F).length = 1 ∧ Rich F := by
  obtain ⟨n,ub⟩ := Physical.oneMore p l c
  have rich := Bridge.richExtra p (by omega)
  refine ⟨n,?_,rich⟩
  by_cases z : (branchBlocks F).length = 1
  · exact z
  have y : (branchBlocks F).length = 0 := by omega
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
#print axioms shape95
end
end MC.Cut.Strip.Fold.Triad.Drop
