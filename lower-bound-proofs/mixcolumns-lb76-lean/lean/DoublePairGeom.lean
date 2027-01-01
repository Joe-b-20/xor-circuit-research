import DoublePairSources
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}
def jointAt (u v i : Nat) := Portals.view i u ∧ Portals.view i v

instance (u v i) : Decidable (jointAt u v i) := by unfold jointAt;infer_instance

def bothSee (u v j k i : Nat) :=
  decide (jointAt u v i ∧ ¬(i = 0 ∧ jointAt u v 1 ∧ jointAt j k 3 ∧ jointAt j k 4))

theorem jointCost : ∀ u ∈ positions, ∀ v ∈ positions, ∀ j ∈ positions, ∀ k ∈ positions,
    u ≠ v → j ≠ k → sum2 (bothSee u v j k) (bothSee j k u v) ≤ 12 := by native_decide

theorem opposite : ∀ u ∈ positions, ∀ v ∈ positions, ∀ j ∈ positions, ∀ k ∈ positions,
    ∀ t ∈ positions, u ≠ v → j ≠ k → jointAt u v 0 → jointAt u v 1 → jointAt j k 3 →
    jointAt j k 4 → ¬jointAt u v t →
    ¬Portals.view t u → ¬Portals.view t v → ¬jointAt j k t ∧ Lens.window 0 &&& Lens.window t = 0 := by
  native_decide

theorem Data.flip (q : Data F X Y) : Data F Y X := by
  have sw (z : Mask) : base F X Y z ↔ base F Y X z := by unfold base;simp only [or_comm,or_assoc]
  refine ⟨q.ok,q.sy,q.sx,Ne.symm q.ne,fun g m n => q.only _ m (fun e => n ((sw _).mp e)),?_,
    fun i t x o => q.split i t x o.symm,fun _ m d => q.parents _ m ((sw _).mpr d),
    fun x d => q.origin _ d.symm⟩
  intro i t;obtain ⟨T,s,d⟩ := q.line _ t;exact ⟨T,s.symm,d⟩

def Hit (F : List Gate) (x : Mask) (i : Nat) := seeAt i x = x ∧
  ∃ g ∈ F, g.1 ≠ g.2 ∧ usedAt F i (val g) ∧ (x = g.1 ∨ x = g.2) ∧ ¬Fits F (val g) x

theorem Data.pay (q : Data F X Y) (a : Source F X u v) (b : Source F Y j k)
    (s : i ∈ positions) (m : Hit F X i) : bothSee u v j k i := by
  obtain ⟨vis,g,mg,neq,use,side,mis⟩ := m
  have both := (a.loc _ s).mp vis
  apply decide_eq_true
  refine ⟨both,?_⟩
  rintro ⟨rfl,v1,v3,v4⟩
  have n : ¬base F X Y (val g) := by
    intro y;have h := q.parents _ mg y
    rcases side with e|e
    · exact a.out (e.symm ▸ h.1)
    exact a.out (e.symm ▸ h.2)
  have miss : ∃ t ∈ positions, usedAt F t (val g) ∧ seeAt t X ≠ X := by
    apply Classical.byContradiction;intro no;apply mis
    intro t p v;exact Classical.byContradiction fun h => no ⟨t,p,v,h⟩
  obtain ⟨t,tp,w,l⟩ := miss
  have pass (x) (d : x = g.1 ∨ x = g.2) (r) (p : r ∈ positions) (k : usedAt F r (val g)) :
      usedAt F r x := by
    rcases d with rfl|rfl
    · exact (q.ok.closed _ mg _ p k).1
    exact (q.ok.closed _ mg _ p k).2
  have ux := pass _ side _ tp w
  have dark := (q.split _ tp _ (.inl rfl) ux).resolve_right l
  have o := opposite _ a.up _ a.vp _ b.up _ b.vp _ tp a.ne b.ne both v1 v3 v4
      (fun h => l ((a.loc _ tp).mpr h)) (a.dark _ tp dark).1 (a.dark _ tp dark).2
  have y : seeAt t Y ≠ Y := fun e => o.1 ((b.loc _ tp).mp e)
  have d := o.2
  obtain ⟨gx,mx,ex,_⟩ := q.origin _ (.inl rfl)
  have wx : X ∈ wires F := ex ▸ tailVal (List.mem_map_of_mem mx)
  obtain ⟨T,_,line⟩ := q.line _ tp
  have et : T = X := by
    have hx := line _ wx a.out ux;unfold Flow.rest at hx;have nz := a.nz;bv_decide
  subst T
  have f (z : Mask) (dz : z = g.1 ∨ z = g.2) : z = 0 ∨ z = X := by
    by_cases st : z ∈ stage F
    · have eq0 := q.only _ mg n _ dz st _ s use
      have eqt := q.only _ mg n _ dz st _ tp w
      unfold seeAt at eq0 eqt;bv_decide
    have wz : z ∈ wires F := by
      rcases dz with rfl|rfl <;> exact allWires q.ok.ok.1 mg (by simp [eqn])
    have h1 := line _ wz st (pass _ dz _ tp w)
    obtain ⟨U,e,at0⟩ := q.line _ s
    have h2 := at0 _ wz st (pass _ dz _ s use)
    unfold Flow.rest seeAt at h1 h2
    unfold seeAt at y vis
    have nz := a.nz
    bv_decide
  have ng : val g ≠ X := fun e => n (.inr (.inl e))
  have q1 := f _ (.inl rfl)
  have q2 := f _ (.inr rfl)
  unfold val at ng
  bv_decide

end
end MC.Cut.Strip.Fold.Triad.Both
