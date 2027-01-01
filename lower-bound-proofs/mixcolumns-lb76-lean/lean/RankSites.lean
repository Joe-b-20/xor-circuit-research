import HarborLeaks
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint Routes Lens Harbor Portals
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
open Classical
variable {F : List Gate} {ρ : Mask → Mask} {g : Gate} {x : Mask} {i j t : Nat}

/-- The restriction is on the actual operands suppressed by the common edit. -/
def Band (F : List Gate) (t : Nat) :=
  ∀ g ∈ F, val g ∉ stage F → ∀ x, x = g.1 ∨ x = g.2 → omitArm F g x → localTo t x

theorem over (j : Nat) (s : j ∈ positions) : primary (col j) ⊆ outputs := by
  have b : ∀ j ∈ positions, (primary (col j)).all outputs.contains := by native_decide
  exact fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp (b _ s) _ h)

theorem lostAt (q : Band F t) (m : g ∈ F) (n : val g ∉ stage F) :
    localTo t (leak F g) := by
  have a (x) (h : x = g.1 ∨ x = g.2) : localTo t (Harbor.lost F g x) := by
    unfold Harbor.lost;split
    next v => exact q _ m n _ h v
    simp [localTo]
  have l := a _ (.inl rfl)
  have r := a _ (.inr rfl)
  unfold localTo at *;unfold leak;bv_decide

theorem onlyBand (p : Valid F) (q : Band F t) (e : Edit F ρ) (z : x ∈ wires F) :
    localTo t (Harbor.diff ρ x) := by
  have stable (y) (v : y ∈ stage F) : localTo t (Harbor.diff ρ y) := by
    simp [localTo,Harbor.diff,e.stable _ v]
  apply ancestors (P:=fun y => localTo t (Harbor.diff ρ y)) p.ok.1 _ _ z
  · exact fun _ h _ => stable _ ((stageInfo p.fr).1 h)
  intro k m l r
  by_cases n : val k ∈ stage F
  · exact stable _ n
  have a := lostAt q m n
  rw [e.delta m n]
  unfold localTo at *;bv_decide

theorem noCommon (p : Valid F) (q : Band F t) (s : t ∈ positions)
    (a : i ∈ positions) (b : j ∈ positions)
    (d : Lens.window i &&& Lens.window j &&& ~~~stripe t = 0)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) (v : usedAt F j x) : False := by
  let P := fun y => usedAt F i y → usedAt F j y → y ∈ stage F
  suffices P x from n (this u v)
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ w _ _ _ => (stageInfo p.fr).1 w
  intro k h l r o z
  by_cases w : val k ∈ stage F
  · exact w
  obtain ⟨l1,l2⟩ := p.closed _ h _ a o
  obtain ⟨r1,r2⟩ := p.closed _ h _ b z
  have left := l l1 r1
  have right := r l2 r2
  have one (y) (side : y = k.1 ∨ y = k.2) (st : y ∈ stage F) : localTo t y := by
    by_cases yes : Fits F (val k) y
    · have l := yes i a o
      have r := yes j b z
      unfold seeAt at l r;unfold localTo; bv_decide
    exact q k h w y side ⟨st,yes⟩
  have h1 := one _ (.inl rfl) left
  have h2 := one _ (.inr rfl) right
  exact keepAll h left right (laneOf s (by unfold localTo at h1 h2;unfold val;bv_decide)) p.ok.1 p.fr

theorem zeroSafe (p : Valid F) (q : Band F 7) (e : Edit F ρ)
    (m : x ∈ primary (col 0)) : ρ x = x := by
  have z : 0 ∈ positions := by decide
  have t : 7 ∈ positions := by decide
  let P := fun y => usedAt F 0 y → ρ y = y
  suffices P x from this (selected m)
  apply ancestors (P:=P) p.ok.1 _ _ (p.ok.2 _ (over _ z m))
  · exact fun _ w _ _ => e.stable _ ((stageInfo p.fr).1 w)
  intro k h l r o
  by_cases n : val k ∈ stage F
  · exact e.stable _ n
  obtain ⟨a,b⟩ := p.closed _ h _ z o
  have one (y) (side : y = k.1 ∨ y = k.2) (eq : ρ y = y) : arm F ρ k y = y := by
    rw [arm];split
    next w =>
      have lay := q k h n y side w
      apply (w.2 _).elim
      intro j sj u
      have tab : ∀ j ∈ positions, stripe 7 &&& Lens.window j = stripe 7 ∨
          Lens.window 0 &&& Lens.window j &&& ~~~stripe 7 = 0 := by native_decide
      rcases tab _ sj with v|v
      · unfold seeAt;unfold localTo at lay;bv_decide
      exact (noCommon p q t z sj v (tailVal (List.mem_map_of_mem h)) n o u).elim
    exact eq
  rw [e.rule _ h n,Harbor.join,one _ (.inl rfl) (l a),one _ (.inr rfl) (r b)]
  rfl

end
end MC.Cut.Strip.RankEdit
