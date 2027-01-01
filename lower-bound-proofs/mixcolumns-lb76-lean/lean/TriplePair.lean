import TripleBands
import DropBatch
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h k : Gate} {X Y Z : Mask} {ρ : Mask → Mask}
variable {i j t r : Nat} {a d : Spot} {x y : Mask} {I : Word}
variable {u v : Nat} {P : Bundle.Plan}

namespace ReaderCount

theorem member (m : NextReader F X g) (u : ρ X = 0) : g ∈ F.filter (freeMap F ρ) :=
  List.mem_filter.mpr ⟨m.1,charge u m⟩

/-- Across two signals, only the gate for their sum can charge both. -/
theorem three (p : Valid F) (n : Y ≠ Z) (ry : TwoReaders F Y) (rz : TwoReaders F Z)
    (y : ρ Y = 0) (z : ρ Z = 0) :
    3 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,h,gh,m,o⟩ := ry
  obtain ⟨i,j,ij,r,s⟩ := rz
  obtain ⟨k,t,ne⟩ : ∃ k, NextReader F Z k ∧ val k ≠ Y ^^^ Z := by
    by_cases d : val i = Y ^^^ Z
    · exact ⟨j,s,fun e => ij (sameGate p.fr s.1 r.1 (d.trans e.symm))⟩
    exact ⟨i,r,d⟩
  have gk : g ≠ k := fun eq => ne (pairVal (eq ▸ m) t n)
  have hk : h ≠ k := fun eq => ne (pairVal (eq ▸ o) t n)
  exact subLen (show [g,h,k].Nodup by simp [gh,gk,hk])
    (show [g,h,k] ⊆ F.filter (freeMap F ρ) by simp [member m y,member o y,member t z])

/-- Two different operands sharing one stripe cannot have a common
nonstage reader. The stage would already contain that gate. -/
theorem four (p : Valid F) (fy : Foreign F Y) (fz : Foreign F Z)
    (s : u ∈ positions) (ly : localTo u Y) (lz : localTo u Z) (n : Y ≠ Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) (y : ρ Y = 0) (z : ρ Z = 0) :
    4 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,h,gh,m,o⟩ := ry
  obtain ⟨i,j,ij,r,t⟩ := rz
  have ne {g h : Gate} (q : NextReader F Y g) (w : NextReader F Z h) : g ≠ h := by
    intro eq;subst h
    exact separate p s ly lz n (RankEdit.Pair.present p fy) (RankEdit.Pair.present p fz)
      (member q y) (q.2.2.1.imp Eq.symm Eq.symm) (w.2.2.1.imp Eq.symm Eq.symm)
  exact subLen (show [g,h,i,j].Nodup by simp [gh,ij,ne m r,ne m t,ne o r,ne o t])
    (show [g,h,i,j] ⊆ F.filter (freeMap F ρ) by
      simp [member m y,member o y,member r z,member t z])

theorem solo (p : Valid F) (bx : Fold.Band F r 7 X) (nf : ¬Forked F r)
    (lin : Lin ρ) (fix : ∀ x, localTo 7 x → ρ x = x)
    (away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (y : ρ Y = 0) (z : ρ Z = 0) :
    Solo F r ρ ∧ ∃ a, a ∈ arrivals F r := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [bx.count];decide)
  have w : Ripple.InStripe F r 7 := fun a h => by rw [bx.imports _ h];exact bx.lane
  refine ⟨⟨district p w m,nf,lin,fix,?_⟩,_,m⟩
  intro j ne b h
  rcases away j ne b h with e|e <;> rw [e] <;> assumption

end ReaderCount

/-- Five free gates reduce the cube construction and its repairs to
a net cost of at most seven. -/
theorem allOnOneSharp (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (s : t ∈ positions) (n : t ≠ 7) (x : localTo t X) (y : localTo t Y) (z : localTo t Z)
    (cover : ∀ r, ∀ a ∈ arrivals F r, Portals.signal F a = X ∨
      Portals.signal F a = Y ∨ Portals.signal F a = Z) (rx : TwoReaders F X)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) : Charge F 7 := by
  have a := x;have b := y;have c := z
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  have A := spreadEq s a;have B := spreadEq s b;have C := spreadEq s c
  obtain ⟨ne,k⟩ := ind.2.2.2
  unfold Portals.plane at k
  have m : X ≠ Z := by bv_decide
  have o : X ^^^ Y ^^^ Z ≠ 0 := by bv_decide
  have l := Ripple.oneSpace t
  have j := nonzero s (l.add (l.add a b) c) o
  rw [nibXor,nibXor] at j
  obtain ⟨f,v,h,⟨d,g,i⟩,out⟩ := chooseAxis t s _ _ _
    (nonzero s a ind.1.1) (nonzero s b ind.2.1.1) (nonzero s c ind.2.2.1.1)
    (fun e => ne (A.symm.trans ((congrArg (spread t) e).trans B)))
    (fun e => m (A.symm.trans ((congrArg (spread t) e).trans C)))
    (fun e => yz (B.symm.trans ((congrArg (spread t) e).trans C))) j
  have zero : squash t f v X = 0 ∧ squash t f v Y = 0 ∧ squash t f v Z = 0 := by
    simp only [squash,d,g,i,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  obtain ⟨P,w,inc,sup,cost⟩ := ReaderCount.buildCube p ind s a b c
  have diff : Delta P (squash t f v) := by
    intro x
    have e := out (nib t x)
    rw [A,B,C,projectPart s] at e
    rw [show squash t f v x ^^^ x = (x &&& stripe t) ^^^ (if dot f (nib t x) then spread t v else 0)
      by unfold squash erase;bv_decide]
    exact sup e
  have lin := squashLin s f v
  have pr := cubePrice t s n f v
  have save := saveFive p ind rx ry rz lin zero.1 zero.2.1 zero.2.2
  refine closed p lin w (squashImages p w s inc h) (single diff) ?_ (by omega)
  intro r j m
  rcases cover _ _ m with e|e|e <;> rw [e]
  · exact zero.1
  · exact zero.2.1
  exact zero.2.2

/-- The two ordinary masks occupy one stripe. Build their sum for one
gate, project their plane for eight, and supply stripe-seven transfers for five. -/
theorem ordinaryPairSeven (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F r 7 X) (nf : ¬Forked F r) (rich : Rich F)
    (us : u ∈ positions) (un : u ≠ 7) (ly : localTo u Y) (lz : localTo u Z)
    (away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) : Charge F 10 := by
  have fy := ind.2.1;have fz := ind.2.2.1
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  obtain ⟨P,b,inc,cost⟩ := start p
  have y := inc (RankEdit.Pair.present p fy)
  have z := inc (RankEdit.Pair.present p fz)
  obtain ⟨Q,c,up,su,v⟩ := b.extendBase y z (laneOf us ((Ripple.oneSpace u).add ly lz))
  obtain ⟨ρ,R,q,h,j,e,k,allU,d,t⟩ :=
    injectPair us un ly lz fy.1 fz.1 yz c (up.base y) (up.base z) su
  obtain ⟨w,a,m⟩ := ReaderCount.solo p bx nf q.toLin
    (fun _ l => q.outside _ (other us bx.pos un l)) away h j
  have save := ReaderCount.four p fy fz us ly lz yz ry rz h j
  have sub := inc.trans (up.base.trans k)
  have img : Images F R ρ := by
    intro x mx
    by_cases o : nib u x = 0
    · rw [q.outside _ o];exact sub mx
    have l := (stageInfo p.fr).2.2.1 _ mx _ us o
    exact allU x l
  exact w.finish (N:=5) e img d m
    (.inr ⟨by decide,Nat.le_of_eq bx.count,sub,rich⟩) (by omega)

/-- Distinct ordinary stripes permit two independent projections. The
stripe-seven side at block 5 or 6 requires at most two masks on a single stripe. -/
theorem distinctPairSeven (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F r 7 X) (nf : ¬Forked F r) (ne : r ≠ 2)
    (us : u ∈ positions) (vs : v ∈ positions) (un : u ≠ 7) (vn : v ≠ 7) (uv : u ≠ v)
    (ly : localTo u Y) (lz : localTo v Z)
    (away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) : Charge F 10 := by
  have fy := ind.2.1;have fz := ind.2.2.1
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  obtain ⟨σ,k,z,_⟩ := (Drop.batchNil p).addOne p vs vn (by simp) lz (RankEdit.Pair.present p fz) fz.1
  obtain ⟨ρ,q,h,o⟩ := k.addOne p us un (by simp [uv]) ly (RankEdit.Pair.present p fy) fy.1
  have j : ρ Z = 0 := (o _ vs uv.symm _ lz).trans z
  obtain ⟨P,b,img,fix,cost⟩ := q.ready p
  have eq := q.outside 7 bx.pos (by simp [Ne.symm un,Ne.symm vn])
  obtain ⟨w,a,m⟩ := ReaderCount.solo p bx nf q.lin eq away h j
  have save := ReaderCount.three p yz ry rz h j
  have n := w.q.count nf;rw [bx.count] at n
  have both : Together ((targets F r 7).map ρ) := by
    have c := (only7 w.q (List.mem_filter.mp (arrival.mp m).2.1).1 (arrival.mp m).2.2.1).2
    rcases c.resolve_left ne with y|y
    · exact ⟨4,by decide,fun _ m => (w.region m).2.1 y⟩
    exact ⟨6,by decide,fun _ m => (w.region m).2.2 y⟩
  obtain ⟨Q,e,inc,v,t⟩ := keepBoth b (by rw [List.length_map];exact n) both
  have repair : Repair Q ρ 10 := fun R r u => fix R r (inc.trans u)
  exact account p q.lin e (fun _ m => inc (img _ m)) w.same (w.border v) repair (by omega)

end
end MC.Cut.Strip.Fold.Triad
