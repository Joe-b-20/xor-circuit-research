import RankEntry
import RankMatrix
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

structure Duo (F : List Gate) (X Y : Mask) (w : Nat) : Prop where
  p : Valid F
  ax : X ∈ stage F
  ay : Y ∈ stage F
  nx : X ≠ 0
  ny : Y ≠ 0
  sx : localTo 7 X
  sy : localTo w Y
  pos : w ∈ positions
  nw : w ≠ 7
  even : ev (nib 7 X)
  limits : ∀ g ∈ F, val g ∉ stage F → ∀ z, z=g.1 ∨ z=g.2 → omitArm F g z → z=X ∨ z=Y

theorem apart (a : i ∈ positions) (b : j ∈ positions) (n : i ≠ j) :
    stripe i &&& stripe j = 0 :=
  (show ∀ i ∈ positions, ∀ j ∈ positions, i ≠ j → stripe i &&& stripe j = 0 by native_decide) _ a _ b n

theorem Duo.ofX (q : Duo F X Y w) : X ≠ Y := by
  have s := q.sx; have t := q.sy; have a := apart q.pos (by decide : 7 ∈ positions) q.nw
  have n := q.ny;unfold localTo at s t;bv_decide

theorem Duo.outer (q : Duo F X Y w) : X ^^^ Y ∉ stage F := by
  intro u
  have s := q.sx;have t := q.sy;have n := q.nx;have k := q.ny
  have a := apart q.pos (by decide : 7 ∈ positions) q.nw
  unfold localTo at s t
  have nz : nib 7 (X ^^^ Y) ≠ 0 := by
    intro e
    have v := extract 7 (by decide) (X ^^^ Y) 0 (by rw [e];exact (nib0 _).symm)
    bv_decide
  have b := (stageInfo q.p.fr).2.2.1 _ u 7 (by decide) nz
  unfold localTo at b;bv_decide

def cutX (F : List Gate) (X Y : Mask) (g : Gate) (z : Mask) :=
  (z=X ∨ z=X ^^^ Y) ∧ ¬Fits F (val g) X
def cutY (F : List Gate) (Y : Mask) (g : Gate) (z : Mask) :=
  z=Y ∧ ¬Fits F (val g) Y
def cut (F : List Gate) (X Y : Mask) (g : Gate) (z : Mask) :=
  cutX F X Y g z ∨ cutY F Y g z
def arg (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) (g : Gate) (z : Mask) :=
  if cut F X Y g z then 0 else ρ z
def combine (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) (g : Gate) :=
  if val g = X ^^^ Y then X else arg F X Y ρ g g.1 ^^^ arg F X Y ρ g g.2
def skip (F : List Gate) (X Y : Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (val g=X ^^^ Y ∨ cut F X Y g g.1 ∨ cut F X Y g g.2))
def saved (F : List Gate) (X Y : Mask) := (F.filter (skip F X Y)).length

structure Rewrite (F : List Gate) (X Y : Mask) (ρ : Mask → Mask) : Prop where
  stable : ∀ x ∈ stage F, ρ x = x
  rule : ∀ g ∈ F, val g ∉ stage F → ρ (val g) = combine F X Y ρ g

theorem existsRewrite (p : Valid F) : ∃ ρ, Rewrite F X Y ρ := by
  suffices ∀ G : List Gate, Fresh G → wellFormed G →
      ∃ ρ : Mask → Mask, (∀ x ∈ stage F, ρ x = x) ∧
        ∀ g ∈ G, val g ∉ stage F → ρ (val g) = combine F X Y ρ g by
    obtain ⟨ρ,k,h⟩ := this _ p.fr p.ok.1
    exact ⟨ρ,k,h⟩
  intro G
  induction G with
  | nil => exact fun _ _ => ⟨id,fun _ _ => rfl,by simp⟩
  | cons g G ih =>
    intro fr w
    obtain ⟨⟨a,b⟩,wf⟩ := wf_cons.mp w
    obtain ⟨ρ,k,h⟩ := ih fr.2 wf
    by_cases n : val g ∈ stage F
    · refine ⟨ρ,k,?_⟩
      intro t m u;rcases List.mem_cons.mp m with rfl|m
      · exact (u n).elim
      exact h _ m u
    let τ := fun x => if x = val g then combine F X Y ρ g else ρ x
    have e (x) (m : x ∈ wires G) : τ x = ρ x := if_neg (fun (l : x = val g) => fr.1 (l ▸ m))
    have j (t : Gate) (l : t.1 ∈ wires G) (r : t.2 ∈ wires G) : combine F X Y τ t = combine F X Y ρ t := by
      simp only [combine,arg,e _ l,e _ r]
    refine ⟨τ,fun x m => (if_neg (fun (u : x = val g) => n (u ▸ m)) : τ x = ρ x).trans (k _ m),?_⟩
    intro t m u
    rcases List.mem_cons.mp m with rfl|m
    · rw [j _ a b];exact if_pos rfl
    rw [e _ (tailVal (List.mem_map_of_mem m)),h _ m u,j _ (allWires wf m (by simp [eqn]))
      (allWires wf m (by simp [eqn]))]


theorem producer (p : Valid F) (n : x ∉ stage F) (u : x ∈ wires F) :
    ∃ g ∈ F, val g = x :=
  List.mem_map.mp ((List.mem_append.mp u).resolve_right (fun d => n ((stageInfo p.fr).1 d)))

theorem Rewrite.reset (q : Duo F X Y w) (e : Rewrite F X Y ρ) (u : X ^^^ Y ∈ wires F) :
    ρ (X ^^^ Y) = X := by
  obtain ⟨g,m,v⟩ := producer q.p q.outer u
  have n : val g ∉ stage F := v.symm ▸ q.outer
  simpa [v,combine] using e.rule g m n

theorem Rewrite.fits (q : Duo F X Y w) (e : Rewrite F X Y ρ) (z : x ∈ wires F)
    (n : x ∉ stage F) (d : x ≠ X ^^^ Y) : Fits F x (ρ x) := by
  let P := fun x => x ∉ stage F → x ≠ X ^^^ Y → Fits F x (ρ x)
  suffices P x from this n d
  apply ancestors (P:=P) q.p.ok.1 _ _ z
  · exact fun y m _ b => (b ((stageInfo q.p.fr).1 m)).elim
  intro g m l h o neq i s u
  obtain ⟨a,b⟩ := q.p.closed _ m _ s u
  have f (x) (side : x=g.1 ∨ x=g.2) (d : P x) (v : usedAt F i x) :
      seeAt i (arg F X Y ρ g x) = arg F X Y ρ g x := by
    unfold arg;split
    · simp [seeAt]
    next no =>
      by_cases r : x = X ^^^ Y
      · subst x
        rw [e.reset q (allWires q.p.ok.1 m (by rcases side with h|h <;> simp [h,eqn]))]
        exact (Classical.byContradiction (fun k => no (.inl ⟨.inr rfl,k⟩)) :
          Fits F (val g) X) _ s u
      by_cases c : x ∈ stage F
      · rw [e.stable _ c]
        apply Classical.byContradiction;intro k
        have y : ¬Fits F (val g) x := fun r => k (r _ s u)
        rcases q.limits _ m o _ side ⟨c,y⟩ with rfl|rfl
        · exact no (.inl ⟨.inl rfl,y⟩)
        exact no (.inr ⟨rfl,y⟩)
      exact d c r _ s v
  have l1 := f _ (.inl rfl) l a;have l2 := f _ (.inr rfl) h b
  rw [e.rule g m o,combine,if_neg neq];unfold seeAt at l1 l2 ⊢;bv_decide

end
end MC.Cut.Strip.RankEdit.Pair
