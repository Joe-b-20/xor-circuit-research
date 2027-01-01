import StageDebt
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}


theorem threeFrame (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3)
    (rich : Rich F) (y : (branchBlocks F).length = 0) :
    ∃ r s k t u v X Y Z, affected F = [r,s,k] ∧ Frame F r s k t u v X Y Z := by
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
  exact ⟨r,s,k,t,u,v,X,Y,Z,a,q⟩

theorem straightSet (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3)
    (rich : Rich F) (st : Physical.Straight95 F) :
    affected F = [0,2,3] ∧ 1 ≤ Joint.paid F 7 := by
  obtain ⟨_,y,no,⟨P,e,w,b,_,_⟩,_⟩ := st
  have j : Bundle.Stage.gain P 1 = 0 ∨ Bundle.Stage.gain P 2 = 0 := by
    apply Classical.byContradiction;intro d
    apply no;intro i h
    apply Classical.byContradiction;intro nh
    have s : i ∈ positions := by rcases h with rfl|rfl <;> decide
    have z : Bundle.W P i = 0 := by
      rw [Bundle.W,e];exact Bridge.missing p s nh
    have t := (Bundle.Stage.gainBound w s).2.2.2.mpr (.inr z)
    apply d;rcases h with rfl|rfl
    · exact .inl t
    exact .inr t
  have pos : 1 ≤ Joint.paid F 7 := e ▸ (Bundle.Stage.shortWithMissing w (by omega) j).1
  obtain ⟨r,s,k,t,u,v,X,Y,Z,a,q⟩ := threeFrame p l n rich y
  have b2 : 2 ∈ affected F := by
    have c := (q.necessary history94.cost l).2
    simp [a];omega
  have sup : affected F ⊆ [0,2,3] := by
    have table : ∀ i ∈ blocks, ∀ j ∈ blocks, ∀ k ∈ blocks, [i,j,k].Nodup →
        2 ∈ [i,j,k] → (0 ∈ [i,j,k] ∨ 3 ∈ [i,j,k]) →
        ¬[i,j,k] ⊆ [2,3,6] ∧ ¬[i,j,k] ⊆ [0,2,5] ∧ ¬[i,j,k] ⊆ [0,2,6] →
        ¬[i,j,k] ⊆ [2,3,7] → ¬[i,j,k] ⊆ [2,3,5] → ¬[i,j,k] ⊆ [0,2,7] →
        [i,j,k] ⊆ [0,2,3] := by native_decide
    have inc : affected F ⊆ blocks := fun _ m => (List.mem_filter.mp m).1
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    have o := Physical.mustCross p (by omega)
    have y := Physical.excluded p l
    rw [a] at inc nd o y b2 ⊢
    apply table r (inc (by simp)) s (inc (by simp)) k (inc (by simp)) nd b2 o y
    · intro w;rw [←a] at w;have := Physical.last237 p w;omega
    · intro w;rw [←a] at w;have := Physical.last235Strong p w;omega
    · intro w;rw [←a] at w;have := Physical.paid027 p w pos;omega
  have ord : ∀ D : Nat → Bool, (blocks.filter D).length = 3 →
      blocks.filter D ⊆ [0,2,3] → blocks.filter D = [0,2,3] := by
    intro D
    unfold blocks
    simp only [List.filter_cons,List.filter_nil]
    cases D 0 <;> cases D 2 <;> cases D 3 <;> cases D 5 <;> cases D 6 <;> cases D 7 <;> decide
  exact ⟨ord _ n sup,pos⟩

theorem straightFrame (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3)
    (rich : Rich F) (st : Physical.Straight95 F) :
    ∃ u v X Y Z, Frame F 2 0 3 7 u v X Y Z ∧ u ≠ 7 ∧ v ≠ 7 ∧ u ≠ v := by
  have e := (straightSet p l n rich st).1
  obtain ⟨r,s,k,t,u,v,X,Y,Z,a,q⟩ := threeFrame p l n rich st.2.1
  rw [e] at a
  simp only [List.cons.injEq,and_true] at a
  obtain ⟨rfl,rfl,rfl⟩ := a
  have j := (q.necessary history94.cost l).2
  have b : u = 7 := by omega
  subst u
  have o : Frame F 2 0 3 7 t v Y X Z :=
    ⟨p,rich,q.rank,by decide,by decide,by decide,q.byy,q.bx,q.bz,q.ny,q.nx,q.nz,
      fun j a m => by rcases q.cover j a m with w|w|w <;> simp [w]⟩
  have out : ∀ {r i A}, Fold.Band F r i A → (r=0 ∨ r=3) → i ≠ 7 := by
    rintro r i A a eq rfl
    obtain ⟨h,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
      rw [a.count];decide)
    have y := (only7 (ReaderCount.bandDistrict p a) (List.mem_filter.mp (arrival.mp m).2.1).1
      (arrival.mp m).2.2.1).2
    omega
  have ht := out o.byy (.inl rfl)
  have hv := out o.bz (.inr rfl)
  refine ⟨t,v,Y,X,Z,o,ht,hv,?_⟩
  intro tv;subst v
  obtain ⟨S,ok,cost⟩ := ordinaryPairSeven p o.ind o.bx o.nx rich o.byy.pos ht o.byy.lane
    o.bz.lane o.away (bandReaders p o.byy) (bandReaders p o.bz)
  have := history94.cost ok;omega

#print axioms straightFrame
end
end MC.Cut.Strip.Fold.Triad.Drop
