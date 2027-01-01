import DropCrowd
import TripleTwo
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

theorem twoOrdinaryAtTwo (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F 2 7 X) (nf : ¬Forked F 2) (rich : Rich F)
    (us : u ∈ positions) (vs : v ∈ positions) (un : u ≠ 7) (vn : v ≠ 7) (uv : u ≠ v)
    (ly : localTo u Y) (lz : localTo v Z)
    (away : ∀ j, j ≠ 2 → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) : Charge F 11 := by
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
  obtain ⟨Q,e,inc,v,t⟩ := ReaderCount.price rich q b im n (fun _ m => (w.region m).1 rfl)
  have repair : Repair Q ρ 10 := fun R r u => fix R r (inc.trans u)
  exact account p q.lin e (fun _ m => inc (im _ m)) w.same (w.border v) repair (by omega)

structure Frame (F : List Gate) (r s k t u v : Nat) (X Y Z : Mask) : Prop where
  ok : Valid F
  rich : Rich F
  rank : Independent3 F
  rs : r ≠ s
  sk : s ≠ k
  kr : k ≠ r
  bx : Fold.Band F r t X
  byy : Fold.Band F s u Y
  bz : Fold.Band F k v Z
  nx : ¬Forked F r
  ny : ¬Forked F s
  nz : ¬Forked F k
  cover : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s ∨ j = k

namespace Frame
variable (q : Frame F r s k t u v X Y Z)
include q

theorem turn : Frame F s k r u v t Y Z X :=
  ⟨q.ok,q.rich,q.rank,q.sk,q.kr,q.rs,q.byy,q.bz,q.bx,q.ny,q.nz,q.nx,
   fun j a m => by rcases q.cover j a m with e|e|e <;> simp [e]⟩

theorem away : ∀ j, j ≠ r → ∀ a ∈ arrivals F j, Portals.signal F a = Y ∨ Portals.signal F a = Z := by
  intro j e a m
  rcases (q.cover j a m).resolve_left e with rfl|rfl
  · exact .inl (q.byy.imports _ m)
  exact .inr (q.bz.imports _ m)

theorem all : ∀ j, ∀ a ∈ arrivals F j, Portals.signal F a = X ∨
    Portals.signal F a = Y ∨ Portals.signal F a = Z := by
  intro j a m
  by_cases e : j = r
  · exact .inl (q.bx.imports _ (e ▸ m))
  exact .inr (q.away _ e _ m)

theorem foreign : ∀ x, Foreign F x → x = X ∨ x = Y ∨ x = Z := by
  rintro x ⟨n,j,a,m,d⟩
  have e : Portals.signal F a ∈ stage F := by
    rcases q.all j a m with h|h|h <;> rw [h]
    · exact q.bx.st
    · exact q.byy.st
    exact q.bz.st
  rw [RankEdit.Pair.stageArm q.ok m e n d]
  exact q.all j a m

theorem first : Foreign F X := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [q.bx.count];decide)
  have e := q.bx.imports _ m
  exact e ▸ RankEdit.Pair.stageForeign q.ok m (e.symm ▸ q.bx.st)

theorem ind : RankEdit.Pair.three F X Y Z :=
  ⟨q.first,q.turn.first,q.turn.turn.first,RankEdit.Pair.force q.rank (fun x m => by
    rcases q.foreign x m with e|e|e <;> simp [e])⟩

theorem pairSame (floor : Floor88) (t7 : t ≠ 7) (u7 : u ≠ 7) (d : u = v) :
    78 ≤ F.length := by
  subst v
  have p := q.ok
  have hx := bandReaders p q.bx
  have hy := bandReaders p q.byy
  have hz := bandReaders p q.bz
  by_cases eq : t = u
  · subst u
    obtain ⟨S,ok,cost⟩ := allOnOneSharp p q.ind q.bx.pos t7 q.bx.lane q.byy.lane q.bz.lane q.all hx hy hz
    have := floor ok;omega
  have := twoStripes floor p q.ind q.bx.pos q.byy.pos t7 u7 eq q.bx.lane q.byy.lane q.bz.lane q.all hx hy hz
  omega

theorem plain (floor : Floor88) (t7 : t ≠ 7) (u7 : u ≠ 7) (v7 : v ≠ 7) :
    78 ≤ F.length := by
  by_cases tu : t = u
  · exact q.turn.turn.pairSame floor v7 t7 tu
  by_cases tv : t = v
  · exact q.turn.pairSame floor u7 v7 tv.symm
  by_cases uv : u = v
  · exact q.pairSame floor t7 u7 uv
  exact distinctThree floor q.ok q.ind q.bx.pos q.byy.pos q.bz.pos t7 u7 v7 tu tv uv
    q.bx.lane q.byy.lane q.bz.lane q.foreign (bandReaders q.ok q.bx)
    (bandReaders q.ok q.byy) (bandReaders q.ok q.bz)

theorem solo (floor : Floor88) (ht : t = 7) (hu : u ≠ 7) (hv : v ≠ 7)
    (l : F.length ≤ 77) : F.length = 77 ∧ r = 2 := by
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
    obtain ⟨S,ok,cost⟩ := twoOrdinaryAtTwo p q.ind q.bx q.nx q.rich q.byy.pos q.bz.pos hu hv uv
      q.byy.lane q.bz.lane q.away hy hz
    have := floor ok;omega
  obtain ⟨S,ok,cost⟩ := distinctPairSeven p q.ind q.bx q.nx eq q.byy.pos q.bz.pos hu hv uv
    q.byy.lane q.bz.lane q.away hy hz
  have := floor ok;omega

end Frame


namespace Frame
variable (q : Frame F r s k t u v X Y Z)
include q

theorem paired (floor : Floor88) (ht : t = 7) (hu : u = 7) (hv : v ≠ 7)
    (l : F.length ≤ 77) : F.length = 77 ∧ (r = 2 ∨ s = 2) := by
  subst t;subst u
  have rest (j) (a : j ≠ r) (d : j ≠ s) (h) (m : h ∈ arrivals F j) :
      Portals.signal F h = Z :=
    q.bz.imports _ ((((q.cover j _ m).resolve_left a).resolve_left d) ▸ m)
  obtain ⟨S,ok,cost⟩ := twoSeven q.ok q.ind q.bx q.byy q.rs q.nx q.ny q.rich
    q.bz.pos hv q.bz.lane rest (bandReaders q.ok q.bz)
  have := floor ok;split at cost <;> omega

theorem necessary (floor : Floor88) (l : F.length ≤ 77) :
    F.length = 77 ∧ ((r = 2 ∧ t = 7) ∨ (s = 2 ∧ u = 7) ∨ (k = 2 ∧ v = 7)) := by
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
      have := q.paired floor a b c l;omega
    by_cases c : v = 7
    · have := q.turn.turn.paired floor c a b l;omega
    have := q.solo floor a b c l;omega
  by_cases b : u = 7
  · by_cases c : v = 7
    · have := q.turn.paired floor b c a l;omega
    have := q.turn.solo floor b c a l;omega
  by_cases c : v = 7
  · have := q.turn.turn.solo floor c a b l;omega
  have := q.plain floor a b c;omega

theorem special (floor : Floor88) (l : F.length ≤ 77) :
    F.length = 77 ∧ ∃ W, Fold.Band F 2 7 W ∧ ¬Forked F 2 := by
  obtain ⟨a,b⟩ := q.necessary floor l
  refine ⟨a,?_⟩
  rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨X,q.bx,q.nx⟩
  · exact ⟨Y,q.byy,q.ny⟩
  exact ⟨Z,q.bz,q.nz⟩
end Frame

end
end MC.Cut.Strip.Fold.Triad.Drop
