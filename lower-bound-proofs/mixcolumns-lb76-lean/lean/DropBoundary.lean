import DropFrame
import DropLocal
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- Earlier structural estimates used only to go beyond 93 charges. -/
structure History94 : Prop extends Earlier where
  lo : ∀ {K : List Gate}, Valid K → K.length ≤ 79 → 2 ≤ (affected K).length
  pressure : ∀ {K : List Gate}, Valid K →
    88 + 2*(affected K).length + (branchBlocks K).length ≤ routedCost K
  rich : ∀ {K : List Gate}, Valid K →
    routedCost K ≤ 88 + 2*(affected K).length + (branchBlocks K).length → Rich K
  series : ∀ {K : List Gate}, Valid K → ∀ i, ¬(¬Single K (atBlock i) ∨ Forked K i) → straight K i
  fork : ∀ {K : List Gate}, Valid K → K.length ≤ 77 → (affected K).length = 2 →
    1 ≤ (branchBlocks K).length

def Shape94 (F : List Gate) :=
  ((affected F).length = 2 ∧ 1 ≤ (branchBlocks F).length ∧ (branchBlocks F).length ≤ 2) ∨
  ((affected F).length = 3 ∧ (branchBlocks F).length = 0 ∧ F.length = 77 ∧
    ∃ W, Fold.Band F 2 7 W ∧ ¬Forked F 2)

theorem classify94 (e : History94) (p : Valid F) (l : F.length ≤ 77) (z : routedCost F = 94) :
    Shape94 F := by
  have hi := e.pressure p
  have lo := e.lo p (by omega)
  by_cases two : (affected F).length = 2
  · exact .inl ⟨two,e.fork p l two,by omega⟩
  have n : (affected F).length = 3 := by omega
  have y : (branchBlocks F).length = 0 := by omega
  refine .inr ⟨n,y,?_⟩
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
    ⟨p,e.rich p (by omega),ind,nd.1.1,nd.2,Ne.symm nd.1.2,bx,byy,bz,fx,fy,fz,
      fun j _ m => by simpa [a] using e.affectedOf p m⟩
  exact q.special e.cost l

theorem nextBoundary (e : History94) (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧
      94 ≤ routedCost F ∧ (routedCost F = 94 → Shape94 F) := by
  obtain ⟨F,p,b,i,u,z⟩ := through94 e.toEarlier h l
  exact ⟨F,p,b,i,u,z,classify94 e p (by omega)⟩

theorem boundary76 (e : History94) (p : Valid F) (l : F.length ≤ 76) :
    95 ≤ routedCost F ∨ (routedCost F = 94 ∧ (affected F).length = 2 ∧
      1 ≤ (branchBlocks F).length ∧ (branchBlocks F).length ≤ 2) := by
  have lo := charge94 e.toEarlier p (by omega)
  by_cases h : routedCost F = 94
  · rcases classify94 e p (by omega) h with w|⟨_,_,n,_⟩
    · exact .inr ⟨h,w⟩
    omega
  exact .inl (by omega)

end
end MC.Cut.Strip.Fold.Triad.Drop
