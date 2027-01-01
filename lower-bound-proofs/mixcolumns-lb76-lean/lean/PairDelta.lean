import PairSpace
import PairTiles
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

def xMask (F : List Gate) (X Y : Mask) (i : Nat) := if seenX F X Y i then X else 0
def yMask (F : List Gate) (X Y : Mask) := if seenY F X Y then Y else 0

theorem change (q : Duo F X Y w) (e : Rewrite F X Y ρ)
    (s : i ∈ positions) (z : x ∈ wires F) (u : usedAt F i x) :
    plane (xMask F X Y i) (yMask F X Y) (x ^^^ ρ x) := by
  let H := plane (xMask F X Y i) (yMask F X Y)
  have zero : H 0 := .inl rfl
  have stageOk (x) (a : x ∈ stage F) : H (x ^^^ ρ x) := by
    rw [e.stable _ a]; simpa using zero
  have both (v : X ^^^ Y ∈ wires F) : seenY F X Y := by
    obtain ⟨g,m,d⟩ := producer q.p q.outer v
    exact ⟨g,m,d.symm ▸ q.outer,.inl d⟩
  let P := fun x => usedAt F i x → H (x ^^^ ρ x)
  suffices P x from this u
  apply ancestors (P:=P) q.p.ok.1 _ _ z
  · exact fun _ b _ _ => stageOk _ ((stageInfo q.p.fr).1 b)
  intro g m l r v
  by_cases n : val g ∈ stage F
  · exact stageOk _ n
  rw [e.rule _ m n,combine]
  split
  next d =>
    have y : seenY F X Y := ⟨g,m,n,.inl d⟩
    have k : val g ^^^ X = Y := by bv_decide
    rw [k]; exact .inr (.inr (.inl (if_pos y).symm))
  next d =>
    by_cases a : val g = 0
    · have u : g.1 = g.2 := by unfold val at a;bv_decide
      rw [u,a];simpa using zero
    obtain ⟨t,b⟩ := q.p.closed _ m _ s v
    have one (x) (side : x=g.1 ∨ x=g.2) (ih : H (x ^^^ ρ x)) :
        H (x ^^^ arg F X Y ρ g x) := by
      unfold arg;split
      next k =>
        have z : x ^^^ (0 : Mask) = x := by simp
        rw [z]
        rcases k with cx|cy
        · have y : seenX F X Y i := by
            refine ⟨g,m,n,a,d,?_,v⟩
            rcases side with rfl|rfl
            · exact .inl cx
            exact .inr cx
          have f : xMask F X Y i = X := if_pos y
          rcases cx.1 with h|h
          · exact .inr (.inl (h.trans f.symm))
          have v : x ∈ wires F := allWires q.p.ok.1 m (by rcases side with h|h <;> simp [eqn,h])
          have t : yMask F X Y = Y := if_pos (both (h ▸ v))
          exact .inr (.inr (.inr (by rw [h,f,t])))
        have y : seenY F X Y := by
          refine ⟨g,m,n,.inr ?_⟩
          rcases side with rfl|rfl
          · exact .inl cy
          exact .inr cy
        exact .inr (.inr (.inl (cy.1.trans (if_pos y).symm)))
      exact ih
    have h := closePlane (one _ (.inl rfl) (l t)) (one _ (.inr rfl) (r b))
    have k (u v : Mask) : val g ^^^ (u ^^^ v) = (g.1 ^^^ u) ^^^ (g.2 ^^^ v) := by
      unfold val;bv_decide
    rw [k];exact h

def unitAt (w : Nat) (u v : Nib) (t : Nat) : Nib :=
  if t=7 then u else if t=w then v else 0
def pert (F : List Gate) (X Y : Mask) (w i : Nat) :=
  unitAt w (nib 7 (xMask F X Y i)) (nib w (yMask F X Y))

theorem clear (s : i ∈ positions) (b : j ∈ positions) (d : i ≠ j) (a : localTo i x) :
    nib j x = 0 := by
  have h := apart s b d
  apply vanish b
  unfold localTo at a; bv_decide

theorem errAt (q : Duo F X Y w) (e : Rewrite F X Y ρ)
    (s : i ∈ positions) (l : t ∈ positions) : Err ρ i t (pert F X Y w i t) := by
  intro x m
  have a := change q e s (q.p.ok.2 _ (over _ s m)) (selected m)
  have l1 : localTo 7 (xMask F X Y i) := by
    unfold xMask;split;exact q.sx;simp [localTo]
  have l2 : localTo w (yMask F X Y) := by
    unfold yMask;split;exact q.sy;simp [localTo]
  unfold pert unitAt
  by_cases y : t=7
  · subst t
    have v := clear q.pos l q.nw l2
    rcases a with h|h|h|h <;> simp [h,nibXor,v,nib0]
  have u := clear (by decide : 7 ∈ positions) l (Ne.symm y) l1
  by_cases z : t=w
  · subst t
    rcases a with h|h|h|h <;> simp [h,nibXor,u,nib0,y]
  have v := clear q.pos l (Ne.symm z) l2
  rcases a with h|h|h|h <;> simp [h,nibXor,u,v,nib0]

end
end MC.Cut.Strip.RankEdit.Pair
