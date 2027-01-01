import SeparationResult
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh
open MC.Bipolar (scored)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat} {x : MC.Side.Val}

/-- Unit inputs and required outputs which cannot even be paired with
a base or target via the single allowed pure helper. -/
def needed (x : MC.Side.Val) :=
  (([1,2,4,8] ++ MC.Side.targets : List MC.Side.Val).filter fun t =>
    !(MC.Side.base ++ MC.Side.targets).contains (t ^^^ x)).map fun t => t.extractLsb' 0 4

private def allowed (x y : MC.Side.Val) := y ∈ MC.Side.base ++ MC.Side.targets ∨ y = x

private theorem pureAllowed (p : Routes.Valid F) (s : Triple.Pair i j)
    (a : P F i j ⊆ [x]) {v : Mask} (r : v ∈ wires F) (k : nib j v = 0) :
    allowed x (face i v) := by
  by_cases d : face i v ∈ MC.Side.base ++ MC.Side.targets
  · exact .inl d
  rcases liveSource p s r with b | ⟨g,h,t,o,q⟩
  · exact .inl (List.mem_append.mpr (.inl b))
  have pg : pureHelper i j g := by
    unfold pureHelper aux
    rw [o,q,k,t]
    simp [d]
  have m' : face i (val g) ∈ P F i j :=
    List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,pg⟩,rfl⟩
  exact .inr (o.symm.trans (List.mem_singleton.mp (a m')))

/-- Moving by an unpaired unit cannot go between two allowed pure faces
unless one face is zero. -/
private theorem unitStep {u : Nib} (mu : u ∈ unitNibs)
    (out : ((0 : Nib) ++ u) ^^^ x ∉ MC.Side.base ++ MC.Side.targets)
    {v w : MC.Side.Val} (l : allowed x v) (r : allowed x w)
    (e : v ^^^ w = (0 : Nib) ++ u) : v = 0 ∨ w = 0 := by
  have one : u ≠ 0 := (show ∀ t ∈ unitNibs, t ≠ 0 by decide) u mu
  have tab : ∀ u ∈ unitNibs, ∀ v ∈ MC.Side.base ++ MC.Side.targets,
      ∀ w ∈ MC.Side.base ++ MC.Side.targets, v ^^^ w = (0 : Nib) ++ u →
        v = 0 ∨ w = 0 := by native_decide
  rcases l with l|l <;> rcases r with r|r
  · exact tab _ mu _ l _ r e
  · exact (out ((show v = ((0 : Nib) ++ u) ^^^ x by bv_decide) ▸ l)).elim
  · exact (out ((show w = ((0 : Nib) ++ u) ^^^ x by bv_decide) ▸ r)).elim
  bv_decide

private theorem unitNeeded (p : Routes.Valid F) (s : Triple.Pair i j)
    (a : P F i j ⊆ [x]) (u : Nib) (mu : u ∈ unitNibs)
    (out : ((0 : Nib) ++ u) ^^^ x ∉ MC.Side.base ++ MC.Side.targets) :
    scored (sideLow i) (sideLow j) (M F i j) u := by
  apply Classical.byContradiction
  intro no
  have one : u ≠ 0 := of_decide_eq_true (List.all_eq_true.mp
    (show unitNibs.all (fun v => decide (v ≠ 0)) by native_decide) _ mu)
  have inv (x : Mask) (m : x ∈ wires F) : quietUnit u i j x := by
    apply ancestors (P:=quietUnit u i j) p.ok.1 _ _ m
    · intro z v _
      have tab : unitNibs.all (fun u => inputs.all fun z => decide
          (nib i z &&& u = 0 ∨ (nib j z = 0 ∧ nib i z = u ∧ nib 7 z = 0))) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
      unfold quietUnit
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab u mu) z v)
    intro g mg l r
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have hv : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
    obtain ⟨ma,mb⟩ := Flow.parents p mg
    have mc : val g ∈ wires F := tailVal (List.mem_map_of_mem mg)
    by_cases z : nib i (val g) &&& u = 0
    · exact .inl z
    by_cases q : nib j (val g) = 0
    · unfold quietUnit at l r ⊢
      have f : nib j g.1 = 0 ∧ nib j g.2 = 0 := by bv_decide
      have ta := pureAllowed p s a ma f.1
      have tb := pureAllowed p s a mb f.2
      have tc := pureAllowed p s a mc q
      have rl : nib i g.1 = u ∧ nib 7 g.1 = 0 ∨ nib i g.2 = u ∧ nib 7 g.2 = 0 := by bv_decide
      rcases rl with rl|rl
      · have eq : face i g.2 ^^^ face i (val g) = (0 : Nib) ++ u := by unfold face; bv_decide
        rcases unitStep mu out tb tc eq with h|h <;> unfold face at h <;> bv_decide
      have eq : face i g.1 ^^^ face i (val g) = (0 : Nib) ++ u := by unfold face; bv_decide
      rcases unitStep mu out ta tc eq with h|h <;> unfold face at h <;> bv_decide
    unfold quietUnit at l r
    have e (x : Mask) (mx : x ∈ wires F) (n : nib j x = nib j (val g))
        (k : nib i x ^^^ nib i (val g) = u) : False := by
      have v := transitions p s mx mc (n.symm ▸ q) n
      rw [k] at v
      have := v.resolve_left no
      bv_decide
    have vl : nib j g.1 = 0 ∧ nib i g.1 = u ∨ nib j g.2 = 0 ∧ nib i g.2 = u := by bv_decide
    rcases vl with vl|vl
    · exact (e _ mb (by bv_decide) (by bv_decide)).elim
    exact (e _ ma (by bv_decide) (by bv_decide)).elim
  have tab : unitNibs.all (fun w => outputs.any (fun x =>
      decide (nib i x &&& w ≠ 0 ∧ nib 7 x ≠ 0))) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨x,m,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab u mu)
  obtain ⟨h,k⟩ := of_decide_eq_true q
  have v := inv x (p.ok.2 x m)
  unfold quietUnit at v
  exact k (v.resolve_left h).2.2

private theorem targetNeeded (p : Routes.Valid F) (s : Triple.Pair i j)
    (a : P F i j ⊆ [x]) (b : x ∉ MC.Side.base ++ MC.Side.targets) {t : MC.Side.Val}
    (m : t ∈ MC.Side.targets) (w : t ^^^ x ∉ MC.Side.base ++ MC.Side.targets) :
    t ∈ D F i j := by
  have step (v : MC.Side.Val) (r : MC.Side.ReachWith (P F i j) (P F i j ++ D F i j) v) :
      allowed x v ∧ (v ∈ MC.Side.targets → v ^^^ x ∉ MC.Side.base ++ MC.Side.targets → v ∈ D F i j) := by
    have cut {z : MC.Side.Val} (q : z ∈ P F i j) : allowed x z ∧
        (z ∈ MC.Side.targets → z ^^^ x ∉ MC.Side.base ++ MC.Side.targets → z ∈ D F i j) := by
      have e := List.mem_singleton.mp (a q)
      exact ⟨.inr e,fun n => (b (List.mem_append.mpr (.inr (e ▸ n)))).elim⟩
    induction r with
    | @base z j =>
      exact ⟨.inl (List.mem_append.mpr (.inl j)),fun n =>
        ((show ∀ y ∈ MC.Side.targets, y ∉ MC.Side.base by native_decide) _ n j).elim⟩
    | @seed z q =>
      rcases List.mem_append.mp q with h|h
      · exact cut h
      exact ⟨.inl (List.mem_append.mpr (.inr (seedCover F i j h))),fun _ _ => h⟩
    | @step y z _ _ g l r =>
      rcases g with g|g
      · refine ⟨.inl (List.mem_append.mpr (.inr g)),?_⟩
        intro q d
        rcases l.1 with h|h <;> rcases r.1 with k|k
        · rcases MC.Side.OneCost.independent _ h _ k q with rfl|rfl
          · simpa using r.2 (by simpa using q) (by simpa using d)
          simpa using l.2 (by simpa using q) (by simpa using d)
        · exact (d ((show y = y ^^^ z ^^^ x by bv_decide) ▸ h)).elim
        · exact (d ((show z = y ^^^ z ^^^ x by bv_decide) ▸ k)).elim
        have nz := (show ∀ y ∈ MC.Side.targets, y ≠ 0 by native_decide) _ q
        exact (nz (by bv_decide)).elim
      exact cut g
  exact (step t (seededFree p s t m)).2 m w

theorem neededScore (p : Routes.Valid F) (s : Triple.Pair i j) (a : P F i j ⊆ [x])
    (b : x ∉ MC.Side.base ++ MC.Side.targets) :
    ∀ t ∈ needed x, scored (sideLow i) (sideLow j) (M F i j) t := by
  intro t m
  obtain ⟨v,q,rfl⟩ := List.mem_map.mp m
  obtain ⟨m,w⟩ := List.mem_filter.mp q
  have out : v ^^^ x ∉ MC.Side.base ++ MC.Side.targets := by simpa using w
  rcases List.mem_append.mp m with h|h
  · have tab : ∀ v ∈ ([1,2,4,8] : List MC.Side.Val),
        v.extractLsb' 0 4 ∈ unitNibs ∧ (0 : Nib) ++ v.extractLsb' 0 4 = v := by native_decide
    obtain ⟨u,e⟩ := tab v h
    exact unitNeeded p s a _ u (by rw [e];exact out)
  exact seedLow _ (targetNeeded p s a b h out)

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
