import PriceFour
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

theorem ordinaryAtTwoFour (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F 2 7 X) (nf : ¬Forked F 2) (rich : Supplied F)
    (us : u ∈ positions) (vs : v ∈ positions) (un : u ≠ 7) (vn : v ≠ 7) (uv : u ≠ v)
    (ly : localTo u Y) (lz : localTo v Z)
    (away : ∀ j, j ≠ 2 → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) : Charge F 10 := by
  have fy := ind.2.1;have fz := ind.2.2.1
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  obtain ⟨σ,k,z,_⟩ := (batchNil p).addOne p vs vn (by simp) lz (RankEdit.Pair.present p fz) fz.1
  obtain ⟨ρ,q,h,o⟩ := k.addOne p us un (by simp [uv]) ly (RankEdit.Pair.present p fy) fy.1
  have j : ρ Z = 0 := (o _ vs uv.symm _ lz).trans z
  obtain ⟨P,b,im,fix,cost⟩ := q.ready p
  have eq := q.outside 7 bx.pos (by simp [Ne.symm un,Ne.symm vn])
  obtain ⟨w,_,_⟩ := ReaderCount.solo p bx nf q.lin eq away h j
  have save := fourEither p fy fz yz ry rz q.lin h j
  have n := w.q.count nf;rw [bx.count] at n
  obtain ⟨Q,e,inc,v,t⟩ := ReaderCount.priceFour rich q b im n (fun _ m => (w.region m).1 rfl)
  have repair : Repair Q ρ 10 := fun R r u => fix R r (inc.trans u)
  exact account p q.lin e (fun _ m => inc (im _ m)) w.same (w.border v) repair (by omega)

namespace Frame
variable (q : Frame F r s k t u v X Y Z)
include q
theorem soloFour (rich : Supplied F) (floor : Floor88) (ht : t = 7) (hu : u ≠ 7) (hv : v ≠ 7)
    (l : F.length ≤ 77) : False := by
  subst t
  have p := q.ok
  have hy := bandReaders p q.byy
  have hz := bandReaders p q.bz
  by_cases uv : u = v
  · subst v
    obtain ⟨S,ok,cost⟩ := ordinaryPairSeven p q.ind q.bx q.nx q.rich q.byy.pos hu q.byy.lane q.bz.lane q.away hy hz
    have := floor ok;omega
  by_cases eq : r = 2
  · subst r
    obtain ⟨S,ok,cost⟩ := ordinaryAtTwoFour p q.ind q.bx q.nx rich q.byy.pos q.bz.pos hu hv uv
      q.byy.lane q.bz.lane q.away hy hz
    have := floor ok;omega
  obtain ⟨S,ok,cost⟩ := distinctPairSeven p q.ind q.bx q.nx eq q.byy.pos q.bz.pos hu hv uv
    q.byy.lane q.bz.lane q.away hy hz
  have := floor ok;omega

theorem pairedFour (rich : Supplied F) (floor : Floor88) (ht : t = 7) (hu : u = 7) (hv : v ≠ 7)
    (l : F.length ≤ 77) : False := by
  subst t;subst u
  have rest (j) (a : j ≠ r) (d : j ≠ s) (h) (m : h ∈ arrivals F j) :
      Portals.signal F h = Z :=
    q.bz.imports _ ((((q.cover j _ m).resolve_left a).resolve_left d) ▸ m)
  obtain ⟨S,ok,cost⟩ := twoSevenFour q.ok q.ind q.bx q.byy q.rs q.nx q.ny rich
    q.bz.pos hv q.bz.lane rest (bandReaders q.ok q.bz)
  have := floor ok;omega

theorem impossible (rich : Supplied F) (floor : Floor88) (l : F.length ≤ 77) : False := by
  by_cases a : t = 7
  · by_cases b : u = 7
    · by_cases c : v = 7
      · subst t;subst u;subst v
        obtain ⟨j,h,m,n⟩ := RankEdit.outside77 q.ok l
        apply (n _).elim
        rcases q.all j h m with e|e|e <;> rw [e]
        · exact q.bx.lane
        · exact q.byy.lane
        exact q.bz.lane
      exact q.pairedFour rich floor a b c l
    by_cases c : v = 7
    · have := q.turn.turn.pairedFour rich floor c a b l;omega
    have := q.soloFour rich floor a b c l;omega
  by_cases b : u = 7
  · by_cases c : v = 7
    · have := q.turn.pairedFour rich floor b c a l;omega
    have := q.turn.soloFour rich floor b c a l;omega
  by_cases c : v = 7
  · have := q.turn.turn.soloFour rich floor c a b l;omega
  have := q.plain floor a b c;omega

end Frame

theorem noStraight (p : Valid F) (l : F.length ≤ 77) (n : (affected F).length = 3)
    (y : (branchBlocks F).length = 0) (u0 : Supplied F) : False := by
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
    ⟨p,⟨1,.inl rfl,u0 1 (.inl rfl)⟩,ind,nd.1.1,nd.2,Ne.symm nd.1.2,bx,byy,bz,fx,fy,fz,
      fun j _ m => by simpa [a] using e.affectedOf p m⟩
  exact q.impossible u0 e.cost l

theorem charge95all (p : Valid F) (l : F.length ≤ 77) :
    95 ≤ routedCost F ∧ 18 + Routes.absent F ≤ Routes.repeats F := by
  have a := charge94 history94.toEarlier p l
  have z : routedCost F ≠ 94 := by
    intro c
    obtain ⟨_,n,y,_,s,_⟩ := at94 p l c
    obtain ⟨P,h,v,t,_⟩ := s.1
    exact noStraight p l n y (supplyAt88 p v h (by omega))
  have := Routes.balance F;omega
#print axioms charge95all
end
end MC.Cut.Strip.Fold.Triad.Drop
