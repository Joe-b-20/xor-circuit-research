import FoldNoPairs
import FoldNetwork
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
variable {X Y Z : Mask}

def squash (f v : Nib) (x : Mask) : Mask :=
  erase 2 x ^^^ (if dot f (nib 2 x) then spread 2 v else 0)

def inside3 (x y z a : Mask) : Bool :=
  [0,x,y,z,x ^^^ y,x ^^^ z,y ^^^ z,x ^^^ y ^^^ z].contains a

theorem findCheck : ∀ x y z : Nib, x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ≠ y → x ≠ z → y ≠ z → x ^^^ y ^^^ z ≠ 0 →
    ∃ f v : Nib, v ∈ atoms4 ∧ (dot f x = false ∧ dot f y = false ∧ dot f z = false) ∧
      ∀ u : Nib, inside3 (spread 2 x) (spread 2 y) (spread 2 z)
        (spread 2 u ^^^ (if dot f u then spread 2 v else 0)) := by native_decide

theorem squashAdd (f v : Nib) (x y : Mask) :
    squash f v (x ^^^ y) = squash f v x ^^^ squash f v y := by
  simp only [squash,erase,(dotAdd f 2).add x y]
  cases h : dot f (nib 2 x) <;> cases y1 : dot f (nib 2 y) <;> simp <;> bv_decide

theorem squashStage (p : Valid F) (b : Build F P) (h : v ∈ atoms4) :
    Images F P (squash f v) := by
  intro x m
  by_cases z : nib 2 x = 0
  · have k : x &&& stripe 2 = 0 := by simpa using MC.Cut.extract 2 (by decide) x 0 (z.trans (nib0 _).symm)
    have y : squash f v x = x := by
      unfold squash;rw [z,if_neg (by simp [dot])];unfold erase;bv_decide
    rw [y];exact List.mem_cons_of_mem _ (b.cover m)
  have l : x &&& stripe 2 = x := (stageInfo p.fr).2.2.1 _ m _ (by decide) z
  have e : erase 2 x = 0 := by unfold erase;bv_decide
  rw [squash,e,show ∀ x : Mask, 0 ^^^ x = x from by intro x;bv_decide];split
  · have v1 := (show ∀ v ∈ atoms4, spread 2 v ∈ (0:Mask)::inputs by native_decide) _ h
    exact List.mem_cons.mpr ((List.mem_cons.mp v1).imp_right fun k => b.cover ((stageInfo p.fr).1 k))
  exact List.mem_cons_self

theorem squashFits (p : Valid F) (h : ∀ r, ∀ k ∈ arrivals F r, squash f v (signal F k) = 0)
    (m : x ∈ wires F) (e : x ∉ stage F) : Fits F x (squash f v x) := by
  intro i s u
  have sp : Space (fun y => squash f v y = 0) :=
    ⟨by simp [squash,erase,nib0,dot],by intro x y a b;rw [squashAdd,a,b];simp⟩
  have k : squash f v (Flow.rest i x) = 0 := Portals.span p sp (h _) _ s rfl _ m u e
  rw [Flow.rest,squashAdd] at k
  have l : squash f v x = squash f v (seeAt i x) := by bv_decide
  rw [l,squash]
  by_cases a : Portals.view i 2
  · have u := (show ∀ j ∈ positions, Portals.view j 2 → ∀ v : Nib,
      seeAt j (spread 2 v) = spread 2 v by native_decide) _ s a v
    split <;> unfold erase seeAt at * <;> bv_decide
  rw [touch s (by decide) a,if_neg (by simp [dot])]
  unfold erase seeAt;bv_decide

theorem squashDiff (x : Mask) :
    spread 2 (nib 2 x) = x &&& stripe 2 := by
  have k : nib 2 (spread 2 (nib 2 x)) = nib 2 x :=
    (show ∀ v : Nib, nib 2 (spread 2 v) = v by native_decide) _
  have u := MC.Cut.extract 2 (by decide) _ _ k
  have l := (show ∀ v : Nib, spread 2 v &&& stripe 2 = spread 2 v by native_decide) (nib 2 x)
  exact l.symm.trans u

theorem squashChoice (a : localTo 2 X) (b : localTo 2 Y) (c : localTo 2 Z)
    (x : X ≠ 0) (y : Y ≠ 0) (z : Z ≠ 0) (n : X ≠ Y) (m : X ≠ Z) (k : Y ≠ Z)
    (o : X ^^^ Y ^^^ Z ≠ 0) :
    ∃ f v : Nib, v ∈ atoms4 ∧ (squash f v X = 0 ∧ squash f v Y = 0 ∧ squash f v Z = 0) ∧
      ∀ q, threeSpace X Y Z (Harbor.diff (squash f v) q) := by
  have A := spreadEq (by decide) a
  have B := spreadEq (by decide) b
  have C := spreadEq (by decide) c
  have ch (u : Mask) (m : localTo 2 u) (h : u ≠ 0) : nib 2 u ≠ 0 := by
    intro e;apply h;rw [←spreadEq (by decide) m,e];decide
  have t : (X ^^^ Y ^^^ Z) &&& stripe 2 = X ^^^ Y ^^^ Z := by
    unfold localTo at a b c;bv_decide
  have s := ch _ t o
  rw [nibXor,nibXor] at s
  obtain ⟨f,v,h,⟨d,g,i⟩,l⟩ := findCheck _ _ _ (ch _ a x) (ch _ b y) (ch _ c z)
    (fun e => n (A.symm.trans ((congrArg _ e).trans B)))
    (fun e => m (A.symm.trans ((congrArg _ e).trans C)))
    (fun e => k (B.symm.trans ((congrArg _ e).trans C))) s
  refine ⟨f,v,h,?_,?_⟩
  · simp only [squash,d,g,i,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  intro q
  have e := l (nib 2 q)
  rw [A,B,C,squashDiff] at e
  have r : Harbor.diff (squash f v) q =
      (q &&& stripe 2) ^^^ (if dot f (nib 2 q) then spread 2 v else 0) := by
    unfold Harbor.diff squash erase;bv_decide
  rw [r]
  simp only [inside3,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at e
  unfold threeSpace plane;bv_decide

end
end MC.Cut.Strip.Fold
