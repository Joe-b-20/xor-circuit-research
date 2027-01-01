import RelayLocal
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
variable {w : Nat} {X Y : Mask} {o : Spot}

theorem allCarry (p : Valid F) (v : ∀ n, CanSave F s n → n ≤ 3) (f : Forked F s) :
    ∃ t, ∀ a ∈ arrivals F s, (signal F a).getLsbD t := by
  obtain ⟨t,⟨i,g⟩,u,e⟩ := f
  obtain ⟨c,q,l,_,w⟩ := firstFork p e
  have z : block c.i = s := w.trans u
  rw [←z] at v ⊢
  exact ⟨_,fun _ m => regionalUniform q v l m⟩

theorem tripleFork (p : Valid F) (e : (arrivals F s).length = 3)
    (u : ∀ a ∈ arrivals F s, signal F a = X) (b : X ≠ 0) : Forked F s := by
  obtain ⟨t,w⟩ := bitOf b
  have le := subLen (show (entries F s t).Nodup from ((slotsDistinct p).filter _).filter _)
    (show entries F s t ⊆ arrivals F s from fun _ m => (fromEntry p m).1)
  have ge := subLen (show (arrivals F s).Nodup from (slotsDistinct p).filter _)
    (show arrivals F s ⊆ entries F s t from fun _ m => intoEntry p m (by rw [u _ m];exact w))
  apply Classical.byContradiction;intro z
  have := evenCount p (r:=s) (t:=t) (fun k => z ⟨t,k⟩)
  omega

def ThreeWay (F : List Gate) (s : Nat) :=
  (arrivals F s).length = 3 ∧ (∀ a ∈ arrivals F s, signal F a ∈ stage F) ∧
    (∃ w ∈ positions, Ripple.InStripe F s w) ∧
    ((Forked F s ∧ ∃ Y, ∀ a ∈ arrivals F s, signal F a = Y) ∨
      (¬Forked F s ∧ ∃ a d o, arrivals F s = [a,d,o] ∧
        signal F a ^^^ signal F d ^^^ signal F o = 0))

theorem At93.three (q : At93 F r s) (p : Valid F) (e : arrivals F s = [a,d,o]) :
    ThreeWay F s := by
  obtain ⟨y,_,u⟩ := q.bound p
  have n : (arrivals F s).length = 3 := by simp [e]
  have st (a) (m : a ∈ arrivals F s) := fullStage p (by omega : Portals.due F s ≤ (arrivals F s).length) m
  have nz (a) (m : a ∈ arrivals F s) : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have h := nz a (by simp [e]);have k := nz d (by simp [e]);have l := nz o (by simp [e])
  obtain ⟨t,v,b⟩ := laneStage p (st _ (by simp [e])) h
  refine ⟨n,st,?_⟩
  rcases tripleLaw p (u (by omega)) e with ⟨j,g⟩|j
  · have m : ∀ i ∈ arrivals F s, signal F i = signal F a := by simp [e,←j,←g]
    exact ⟨⟨t,v,fun _ a => by rw [m _ a];exact b⟩,.inl ⟨tripleFork p n m h,_,m⟩⟩
  obtain ⟨w,z,y⟩ := laneStage p (st _ (by simp [e])) k
  obtain ⟨i,m,x⟩ := laneStage p (st _ (by simp [e])) l
  obtain rfl := sameLane v b h z y k m x j
  have c : localTo t (signal F o) := by unfold localTo at b y ⊢;bv_decide
  refine ⟨⟨t,v,?_⟩,.inr ⟨?_,a,d,o,e,j⟩⟩
  · intro g h;simp [e] at h;rcases h with rfl|rfl|rfl <;> assumption
  intro fork
  obtain ⟨i,w⟩ := allCarry p q.rightLimit fork
  have z1 := congrArg (fun x : Mask => x.getLsbD i) j
  simp [w a (by simp [e]),w d (by simp [e]),w o (by simp [e])] at z1

def Second93 (F : List Gate) (r s t : Nat) (X : Mask) :=
  ((arrivals F s).length = 1 ∧ Forked F s) ∨
  (∃ w Y, Band F s w Y ∧ X ≠ Y ∧
    ((r,s,t,w) ∈ remaining ∨ (s,r,w,t) ∈ remaining) ∧ Forked F s ∧
    (w ≠ 7 → F.length = 77 ∧ t = 7 ∧ ¬atoms4.contains (nib w Y) ∧ (targets F r t).length = 2)) ∨
  ThreeWay F s

theorem At93.shape (q : At93 F r s) (p : Valid F) (l : F.length ≤ 77) :
    ∃ t X, Band F r t X ∧ ¬Forked F r ∧ Second93 F r s t X := by
  obtain ⟨⟨_,_,_,_,_,_,_,nf,_⟩,m,X,u,z,e⟩ := q.simple
  obtain ⟨t,v,k⟩ := laneStage p u z
  have b : Band F r t X := ⟨v,k,u,z,m,e⟩
  refine ⟨t,X,b,nf,?_⟩
  obtain ⟨_,n,y⟩ := q.bound p
  match g : arrivals F s with
  | [] =>
    obtain ⟨i,j,h,k,_,a⟩ := originIn p (r:=s) (of_decide_eq_true (List.mem_filter.mp q.right).2)
    have w := (fromEntry p (r:=s) (a:=(j,h)) (t:=i) (entryMem.mpr ⟨a,k⟩)).1
    rw [g] at w;contradiction
  | [a] => exact .inl ⟨by simp [g],q.one p g⟩
  | [a,d] =>
    have ma : a ∈ arrivals F s := by simp [g]
    have neq : a ≠ d := by
      have nd : (arrivals F s).Nodup := (slotsDistinct p).filter _
      simpa [g] using nd
    have ne := (arrival.mp ma).2.2.2
    have eq : signal F a = signal F d := by
      rcases forced (a:=a) (b':=d) (d:=d) p (y (by simp [g])) ma (by simp [g]) with h|h|h
      · exact h
      · exact h
      exact (ne (by simpa using h)).elim
    have st := equalStage p ma (by simp [g]) neq eq
    obtain ⟨w,a1,a2⟩ := laneStage p st ne
    have c : Band F s w (signal F a) := ⟨a1,a2,st,ne,by simp [g],by simp [g,eq]⟩
    exact .inr (.inl ⟨w,_,c,twoBands p l b c q.left q.right q.rs q.cover nf⟩)
  | [a,d,o] => exact .inr (.inr (q.three p g))
  | _::_::_::_::_ => simp [g] at n

end
end MC.Cut.Strip.Fold
