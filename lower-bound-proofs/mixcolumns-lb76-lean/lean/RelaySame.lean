import RelayPlane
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

def pivots (x y : Nib) : Nib × Nib :=
  ((keys.flatMap fun u => keys.map fun v => (u,v)).find? fun (f,u) =>
    dot f x && !dot f y && dot u y && !dot u x && pairs4.contains (f ||| u)).getD (0,0)

def pairKey (t : Nat) (x y : Nib) :=
  let b := ~~~((pivots x y).1 ||| (pivots x y).2)
  Replay.combine (Replay.atoms t b)

def pivotOK (t : Nat) (x y : Nib) :=
  let f := (pivots x y).1
  let u := (pivots x y).2
  let R := double t t (Replay.spread t x) (Replay.spread t y) f u
  let G := pairKey t x y
  let S := G.map val ++ (0:Mask)::inputs
  R (Replay.spread t x) = 0 ∧ R (Replay.spread t y) = 0 ∧
  readyList (0::inputs) G ∧ G.length ≤ 1 ∧
  keys.all (fun z => S.contains (R (Replay.spread t z))) = true

instance (t : Nat) (x y : Nib) : Decidable (pivotOK t x y) := by unfold pivotOK;infer_instance

theorem pivotCheck : ∀ t ∈ positions, ∀ x y : Nib, x ≠ 0 → y ≠ 0 → x ≠ y → pivotOK t x y := by
  native_decide

open Classical
variable {X Y : Mask}

theorem oneStagePlane (p : Valid F) (a : t ∈ positions) (m : localTo t X) (n : localTo t Y)
    (x : X ∈ stage F) (y : Y ∈ stage F) (nx : X ≠ 0) (ny : Y ≠ 0) (xy : X ≠ Y) :
    ∃ f u, let R := double t t X Y f u
           R X = 0 ∧ R Y = 0 ∧ ∃ P, Build [] P ∧ Images F P R ∧
             X ∈ top P ∧ Y ∈ top P ∧ X ^^^ Y ∈ top P ∧ Bundle.totalCost P ≤ kept F + 2 := by
  have inj (x y) (h : localTo t x) (k : localTo t y) (e : nib t x = nib t y) : x = y :=
    (spreadEq a h).symm.trans ((congrArg (Replay.spread t) e).trans (spreadEq a k))
  have w := pivotCheck t a (nib t X) (nib t Y)
    (fun h => nx (inj X 0 m (by simp [localTo]) (h.trans (nib0 t).symm)))
    (fun h => ny (inj Y 0 n (by simp [localTo]) (h.trans (nib0 t).symm)))
    (fun h => xy (inj X Y m n h))
  unfold pivotOK at w;dsimp only at w
  rw [spreadEq a m,spreadEq a n] at w
  obtain ⟨hx,hy,g,l,all⟩ := w
  obtain ⟨P,c,k⟩ := beginBuild p
  have sub : (0:Mask)::inputs ⊆ top P := fun _ h => List.mem_cons.mpr
    ((List.mem_cons.mp h).imp_right fun i => (stageInfo c.fr).1 i)
  obtain ⟨Q,q,_,o,v⟩ := runList c sub g
  have lane : singleLane (X ^^^ Y) := laneOf a (by unfold localTo at *;bv_decide)
  obtain ⟨U,j,z,h,b⟩ := q.extendBase (List.mem_cons_of_mem _ (q.cover x))
    (List.mem_cons_of_mem _ (q.cover y)) lane
  have d : Build [] U := ⟨j.wf,j.fr,j.core,(stageInfo j.fr).1,j.ready⟩
  refine ⟨_,_,hx,hy,U,d,?_,List.mem_cons_of_mem _ (j.cover x),List.mem_cons_of_mem _ (j.cover y),h,by omega⟩
  intro r s
  by_cases e : nib t r = 0
  · have l : r ∈ top U := List.mem_cons_of_mem _ (j.cover s)
    simpa [double,project,e,dot] using l
  have u := List.all_eq_true.mp all (nib t r) (allKeys _)
  rw [spreadEq a ((stageInfo p.fr).2.2.1 _ s t a e)] at u
  exact z.base (o (List.contains_iff_mem.mp u))

theorem eightChanged (a : t ∈ positions) (h : t ≠ 7) (f u : Nib) (X Y : Mask) :
    Ripple.changed (double t t X Y f u) ≤ 8 := by
  have cnt : ∀ j ∈ positions, j ≠ 7 → (positions.map (fun i => ((primary (col i)).filter
    (fun x => nib j x != 0)).length)).sum = 8 := by native_decide
  apply Nat.le_trans _ (Nat.le_of_eq (cnt t a h))
  apply sumBound
  intro i y
  apply subLen ((Ripple.outputFacts y).1.filter _)
  intro x m
  obtain ⟨d,k⟩ := List.mem_filter.mp m
  refine List.mem_filter.mpr ⟨d,bne_iff_ne.mpr ?_⟩
  intro z
  apply bne_iff_ne.mp k
  change double t t X Y f u x = x
  simp [double,project,z,dot]

end
end MC.Cut.Strip.Fold
