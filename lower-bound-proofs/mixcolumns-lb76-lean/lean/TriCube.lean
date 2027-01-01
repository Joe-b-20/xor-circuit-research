import TriShape
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

local instance (i : Nat) (x : Mask) : Decidable (localTo i x) := inferInstanceAs (Decidable (x &&& stripe i = x))
def squash (t : Nat) (f v : Nib) (x : Mask) :=
  erase t x ^^^ (if dot f (nib t x) then spread t v else 0)
def cube (X Y Z : Mask) := [0,X,Y,Z,X ^^^ Y,X ^^^ Z,Y ^^^ Z,X ^^^ Y ^^^ Z]

theorem chooseAxis : ∀ t ∈ positions, ∀ x y z : Nib, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ≠ y → x ≠ z → y ≠ z → x ^^^ y ^^^ z ≠ 0 →
    ∃ f v : Nib, v ∈ atoms4 ∧ (dot f x = false ∧ dot f y = false ∧ dot f z = false) ∧
      ∀ u : Nib, spread t u ^^^ (if dot f u then spread t v else 0) ∈
        cube (spread t x) (spread t y) (spread t z) := by native_decide

theorem cubePrice : ∀ t ∈ positions, t ≠ 7 → ∀ f v : Nib, bill (squash t f v) ≤ 8 := by
  native_decide

theorem projectPart (s : t ∈ positions) (x : Mask) : spread t (nib t x) = x &&& stripe t := by
  have h := (show ∀ i ∈ positions, ∀ v : Nib, nib i (spread i v) = v ∧ localTo i (spread i v)
    by native_decide) _ s (nib t x)
  exact Eq.trans h.2.symm (MC.Cut.extract t s _ _ h.1)

theorem squashLin (s : t ∈ positions) (f v : Nib) : Lin (squash t f v) := by
  have l : Lin (erase t) := by
    constructor
    · intro x y;unfold erase;bv_decide
    intro i _ x;unfold seeAt erase;bv_decide
  have a := (show ∀ i ∈ positions, ∀ v : Nib, localTo i (spread i v) by native_decide) _ s v
  have e : squash t f v = plus (erase t) (project t (spread t v) f) := by
    funext x;unfold plus squash project;split <;> bv_decide
  rw [e];exact l.merge (linearProj s a f)

theorem squashImages (p : Valid F) (b : Build [] P) (s : t ∈ positions) (i : stage F ⊆ top P)
    (h : v ∈ atoms4) : Images F P (squash t f v) := by
  intro x m
  by_cases z : nib t x = 0
  · have k : x &&& stripe t = 0 := by
      simpa using MC.Cut.extract t s x 0 (z.trans (nib0 _).symm)
    have y : squash t f v x = x := by
      unfold squash;rw [z,noDot];simp only [Bool.false_eq_true,↓reduceIte];unfold erase;bv_decide
    rw [y];exact i m
  have l : x &&& stripe t = x := (stageInfo p.fr).2.2.1 _ m _ s z
  have e : erase t x = 0 := by unfold erase;bv_decide
  rw [squash,e,show ∀ x : Mask, 0 ^^^ x = x from by intro x;bv_decide];split
  · exact inputTop b ((show ∀ i ∈ positions, ∀ v ∈ atoms4, spread i v ∈ (0:Mask)::inputs
       by native_decide) _ s _ h)
  exact List.mem_cons_self

theorem cubeBuild (q : Data F t t X Y Z) :
    ∃ P, Build [] P ∧ stage F ⊆ top P ∧ cube X Y Z ⊆ top P ∧ Bundle.totalCost P ≤ kept F + 3 := by
  obtain ⟨P,b,i,c⟩ := start q.valid
  obtain ⟨mx,my,mz,myz⟩ := q.st
  have a := Ripple.oneSpace t
  obtain ⟨Q,h,k,w,l⟩ := b.extendBase (i mx) (i my) (laneOf q.first (a.add q.x q.y))
  obtain ⟨R,r,u,z,d⟩ := h.extendBase (k.base (i mx)) (k.base (i mz)) (laneOf q.first (a.add q.x q.z))
  obtain ⟨S,e,v,y,f⟩ := r.extendBase (u.base w) (u.base (k.base (i mz)))
    (laneOf q.first (a.add (a.add q.x q.y) q.z))
  have inc := i.trans (grow (grow k u) v).base
  refine ⟨S,e,inc,?_,by omega⟩
  intro x m
  simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self
  · exact inc mx
  · exact inc my
  · exact inc mz
  · exact v.base (u.base w)
  · exact v.base z
  · exact inc myz
  exact y

theorem sameOrdinary (q : Data F t t X Y Z) (n : t ≠ 7) : Charge F 10 := by
  have s := q.first;have a := q.x;have b := q.y;have c := q.z
  have A := spreadEq s a;have B := spreadEq s b;have C := spreadEq s c
  obtain ⟨ne,k⟩ := q.ind
  unfold Portals.plane at k
  have m : X ≠ Z := by bv_decide
  have o : X ^^^ Y ^^^ Z ≠ 0 := by bv_decide
  have l := Ripple.oneSpace t
  have j := nonzero s (l.add (l.add a b) c) o
  rw [nibXor,nibXor] at j
  obtain ⟨f,v,h,⟨d,g,i⟩,out⟩ := chooseAxis t s _ _ _
    (nonzero s a q.fx.1) (nonzero s b q.fy.1) (nonzero s c q.fz.1)
    (fun e => ne (A.symm.trans ((congrArg (spread t) e).trans B)))
    (fun e => m (A.symm.trans ((congrArg (spread t) e).trans C)))
    (fun e => q.neq (B.symm.trans ((congrArg (spread t) e).trans C))) j
  have zero : squash t f v X = 0 ∧ squash t f v Y = 0 ∧ squash t f v Z = 0 := by
    simp only [squash,d,g,i,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  obtain ⟨P,p,inc,u,cost⟩ := cubeBuild q
  have diff : Delta P (squash t f v) := by
    intro x
    have e := out (nib t x)
    rw [A,B,C,projectPart s] at e
    rw [show squash t f v x ^^^ x = (x &&& stripe t) ^^^ (if dot f (nib t x) then spread t v else 0)
      by unfold squash erase;bv_decide]
    exact u e
  have lin := squashLin s f v
  have save := save3 q.valid s b c q.fy q.fz q.fyz lin zero.2.1 zero.2.2
  have pr := cubePrice t s n f v
  exact closed q.valid lin p (squashImages q.valid p s inc h) (single diff)
    (q.eq0 lin zero.1 zero.2.1 zero.2.2) (by omega)

end Triad
end
end MC.Cut.Strip.Fold
