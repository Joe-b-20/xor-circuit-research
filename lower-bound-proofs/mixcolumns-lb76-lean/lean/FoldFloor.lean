import FoldCases
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {o : Spot}

theorem evenUniform (p : Valid F) (h : affected F = [r]) (b : ¬Forked F r)
    (e : ∀ k ∈ arrivals F r, signal F k = T) :
    ∃ n, (arrivals F r).length = 2*n := by
  obtain ⟨_,a,m⟩ := firstArrival p h
  obtain ⟨i,w⟩ := bitOf (show T ≠ 0 by rw [←e _ m];exact (arrival.mp m).2.2.2)
  have y : ¬Branches F r i := fun z => b ⟨_,z⟩
  have l : arrivals F r ⊆ entries F r i := fun _ m => intoEntry p m (by rw [e _ m];exact w)
  have k : entries F r i ⊆ arrivals F r := fun _ m => (fromEntry p m).1
  have n := subLen ((slotsDistinct p).filter _) l
  have d := subLen (((slotsDistinct p).filter _).filter _) k
  exact ⟨_,(Nat.le_antisymm n d).trans (evenCount p y)⟩

theorem pairClean (p : Valid F) (h : affected F = [r]) (b : ¬Forked F r)
    (v : arrivals F r = [a,d]) (e : signal F a = signal F d) : 82 ≤ F.length := by
  have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
  have m : a ∈ arrivals F r := by simp [v]
  have k := equalStage p (d:=d) m (by simp [v]) (by simpa [v] using nd) e
  obtain ⟨t,w,l⟩ := laneStage p k (arrival.mp m).2.2.2
  have z : ∀ u ∈ arrivals F r, signal F u = signal F a := by simp [v,e]
  have q := toLine p h k w l z
  obtain ⟨o,u⟩ := q.exactPrice
  have len : (arrivals F r).length = 2 := by simp [v]
  rcases (u.resolve_left fun y => y.1 rfl).2 with g|⟨_,_,c⟩
  · omega
  have k1 : Net F r t (EitherZero (signal F a)) :=
    ⟨q,fun a m => by rw [z a m];exact l,offCorner c⟩
  exact k1.six b c (by omega)

theorem cases91 (p : Valid F) (v : routedCost F ≤ 91) (h : affected F = [r]) :
    80 ≤ F.length ∧ (F.length = 80 → r = 2 ∧ special F r) ∧
    (¬Forked F r → 82 ≤ F.length) ∧
    (F.length ≤ 81 → (arrivals F r).length = 1 ∨
      (r = 2 ∧ ∃ T ∈ stage F, ∀ k ∈ arrivals F r, signal F k = T)) := by
  obtain ⟨m,k,w⟩ := firstArrival p h
  obtain ⟨l,b⟩ := bounded p m v
  match e : arrivals F r with
  | [] => simp [e] at w
  | [a] =>
    have := one81 p h e
    refine ⟨by omega,by omega,?_,fun _ => .inl rfl⟩
    intro n
    obtain ⟨u,y⟩ := evenUniform (T:=signal F a) p h n (by simp [e])
    rw [e,List.length_cons,List.length_nil] at y;omega
  | [a,d] =>
    have y := pairLaw p v e
    obtain ⟨u,g,k1⟩ := equal80 p h e y
    refine ⟨u,g,fun n => pairClean p h n e y,?_⟩
    intro s
    have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
    have t := equalStage p (r:=r) (a:=a) (d:=d) (by simp [e]) (by simp [e]) (by simpa [e] using nd) y
    exact .inr ⟨by omega,_,t,by simp [y]⟩
  | [a,d,o] =>
    have k1 : (arrivals F r).length = 3 := by simp [e]
    have st (b) (y : b ∈ arrivals F r) := tripleStage p m v k1 y
    rcases tripleLaw p (b k1) e with ⟨x,y⟩|y
    · have z : ∀ k ∈ arrivals F r, signal F k = signal F a := by simp [e,←x,←y]
      have key := st a (by simp [e])
      obtain ⟨_,_,u,g⟩ := uniform p h key z (by omega)
      have := u (by omega)
      refine ⟨by omega,by omega,?_,fun _ => .inr ⟨by omega,_,key,by simpa only [e] using z⟩⟩
      intro n
      obtain ⟨u,l⟩ := evenUniform p h n z;omega
    have := triangle82 p h e st y (triangleNoFork p v e y)
    exact ⟨by omega,by omega,by omega,by omega⟩
  | _::_::_::_::_ => simp [e] at l

theorem floor80 (p : Valid F) (v : routedCost F ≤ 91) : 80 ≤ F.length := by
  by_cases l : F.length ≤ 87
  · have := Lens.transfer p l
    obtain ⟨r,h,_⟩ := concentrated p (by omega) v
    exact (cases91 p v h).1
  omega

theorem small91 (p : Valid F) (v : routedCost F ≤ 91) (l : F.length ≤ 81) :
    routedCost F = 91 ∧ ∃ r, affected F = [r] ∧ Forked F r ∧
      (F.length = 80 → r = 2 ∧ special F r) ∧
      ((arrivals F r).length = 1 ∨
      (r = 2 ∧ ∃ T ∈ stage F, ∀ k ∈ arrivals F r, signal F k = T)) := by
  have := Lens.transfer p (by omega)
  obtain ⟨r,h,_⟩ := concentrated p (by omega) v
  obtain ⟨_,a,d,z⟩ := cases91 p v h
  have k : Forked F r := Classical.byContradiction fun n => by have := d n;omega
  have k' := k
  obtain ⟨t,y,_,m⟩ := k'
  have := forkPrice p m
  exact ⟨by omega,r,h,k,a,z l⟩

end
end MC.Cut.Strip.Fold
