import FreeContact
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

/-- S bounds the mixed lows. R bounds just the portion which can actually
enter through pure wires already available within the invariant A. -/
theorem spaceClosed (p : Valid F) (s : Triple.Pair i j) (S R : List Nib) (A : List MC.Side.Val)
    (bound : ∀ g ∈ M F i j, nib i (val g) ∈ S)
    (sAdd : ∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S)
    (zero : (0:Nib) ∈ R) (add : ∀ x ∈ R, ∀ y ∈ R, x ^^^ y ∈ R)
    (init : MC.Side.base ⊆ A)
    (inside : ∀ x ∈ A, x.extractLsb' 0 4 ∈ S → x.extractLsb' 0 4 ∈ R)
    (mix : ∀ x ∈ MC.Side.targets ++ P F i j, x.extractLsb' 0 4 ∈ R → x ∈ A)
    (step : ∀ x ∈ A, ∀ y ∈ A, x ^^^ y ∈ MC.Side.targets ++ P F i j → x ^^^ y ∈ A) :
    MC.Side.targets ⊆ A := by
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  let good (x : Mask) := (nib j x = 0 → face i x ∈ A) ∧ (nib j x ≠ 0 → nib i x ∈ R)
  have low (x : Mask) : (face i x).extractLsb' 0 4 = nib i x := by unfold face; bv_decide
  have old (x : Mask) (a : good x) (m : nib i x ∈ S) : nib i x ∈ R := by
    by_cases d : nib j x = 0
    · have u := inside _ (a.1 d);rw [low] at u;exact u m
    exact a.2 d
  have inv (x : Mask) (w : x ∈ wires F) : good x := by
    apply ancestors (P:=good) p.ok.1 _ _ w
    · intro y m _
      refine ⟨fun _ => init (faceInputs si (List.mem_map.mpr ⟨y,m,rfl⟩)),?_⟩
      have tab : inputs.all (fun v => decide (nib i v = 0 ∨ nib j v = 0)) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
      intro z;rw [(of_decide_eq_true (List.all_eq_true.mp tab _ m)).resolve_right z];exact zero
    intro g m l r
    have a : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have b : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have v : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
    constructor
    · intro h
      have t := Shear.pureSet p s v h
      rw [Shear.freeSet,List.append_assoc] at t
      rcases List.mem_append.mp t with t|t
      · exact init t
      by_cases d : nib j g.1 = 0
      · rw [faceVal] at t ⊢
        exact step _ (l.1 d) _ (r.1 (by bv_decide)) t
      apply mix _ t
      rw [low,a];exact add _ (l.2 d) _ (r.2 (by bv_decide))
    intro h
    by_cases z : nib i (val g) = 0
    · rw [z];exact zero
    have via (y : Mask) (w : y ∈ wires F) (d : nib j y ≠ 0) (k : nib i y ≠ 0) :
        nib i y ∈ S := by
      obtain ⟨f,n,_,u,_⟩ := fullMixed p s w k d
      rw [←u];exact bound f n
    have goal := via _ v h z
    obtain ⟨l0,r0⟩ := Flow.parents p m
    rw [a]
    by_cases d : nib j g.1 = 0
    · have e : nib j g.2 ≠ 0 := by bv_decide
      by_cases u : nib i g.2 = 0
      · exact add _ (old _ l (by rw [show nib i g.1 = nib i (val g) by bv_decide];exact goal)) _ (r.2 e)
      have other := via _ r0 e u
      exact add _ (old _ l (by
        rw [show nib i g.1 = nib i (val g) ^^^ nib i g.2 by bv_decide]
        exact sAdd _ goal _ other)) _ (r.2 e)
    by_cases e : nib j g.2 = 0
    · by_cases u : nib i g.1 = 0
      · exact add _ (l.2 d) _ (old _ r (by rw [show nib i g.2 = nib i (val g) by bv_decide];exact goal))
      have other := via _ l0 d u
      exact add _ (l.2 d) _ (old _ r (by
        rw [show nib i g.2 = nib i (val g) ^^^ nib i g.1 by bv_decide]
        exact sAdd _ goal _ other))
    exact add _ (l.2 d) _ (r.2 e)
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
  obtain ⟨v,k⟩ := List.mem_filter.mp u
  exact (inv _ (p.ok.2 _ v)).1 (beq_iff_eq.mp k)
end
end MC.Cut.Strip.Fold.Triad.TwoGap

