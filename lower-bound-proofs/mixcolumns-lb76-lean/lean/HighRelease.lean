import NineHigh
import Solo

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act)
open TwoGap.Shear (odd parity)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

/-- Four different stripe-7 triples must each be introduced through
    cancellation on the other two tracked stripes. -/
def HighReleases (F : List Gate) : Prop :=
  ∀ z ∈ ([14,13,11,7] : List Nib), ∃ g ∈ F, usedAt F 7 (val g) ∧
    ¬act (val g) ∧ act g.1 ∧ act g.2 ∧ nib 7 (val g) = z

theorem highReleases (ok : Computes F) (cap : (F.filter charged).length ≤ 32 + over F) :
    HighReleases F := by
  have odds (x : Mask) (m : x ∈ wires F) (a : ¬act x) (n : nib 7 x ≠ 0) : odd x := by
    cases e : odd x
    · have := anyEven33 ok m a n e;omega
    rfl
  intro z hz
  have tab : ([14,13,11,7] : List Nib) ⊆ (primary (col 7)).map (nib 7) := by native_decide
  obtain ⟨x,m,e⟩ := List.mem_map.mp (tab hz)
  have off : ¬act x := of_decide_eq_true (List.all_eq_true.mp
    (show (primary (col 7)).all (fun y => decide (¬act y)) by native_decide) x m)
  let Q := ∃ g ∈ F, usedAt F 7 (val g) ∧ ¬act (val g) ∧ act g.1 ∧ act g.2 ∧ nib 7 (val g) = z
  suffices path F 7 x → ¬act x → nib 7 x = z → Q from this ⟨x,m,.here⟩ off e
  apply ancestors (P:=fun y => path F 7 y → ¬act y → nib 7 y = z → Q)
    ok.1 _ _ (ok.2 _ (RankEdit.over 7 (by decide) m))
  · intro y h _ _ _ u
    have a := List.all_eq_true.mp (show inputs.all (fun t =>
        !([14,13,11,7] : List Nib).contains (nib 7 t)) by native_decide) _ h
    simp [u] at a; simp at hz; grind
  intro g mg l r a t n
  have h : act g.1 = act g.2 := by
    unfold act at t ⊢
    unfold val at t
    bv_decide
  by_cases b : act g.1
  · exact ⟨g,mg,decide_eq_true (.inl a),t,b,h ▸ b,n⟩
  have d : ¬act g.2 := by rwa [←h]
  have eq : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
  by_cases u : nib 7 g.1 = 0
  · exact r (pathParent mg (.inr rfl) a) d (by bv_decide)
  by_cases v : nib 7 g.2 = 0
  · exact l (pathParent mg (.inl rfl) a) b (by bv_decide)
  have j := odds _ (allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)) b u
  have k := odds _ (allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)) d v
  have q : parity z := (show ∀ y ∈ ([14,13,11,7] : List Nib), parity y by decide) z hz
  unfold odd at j k
  unfold TwoGap.Shear.parity at j k q
  exfalso
  bv_decide

theorem highBranch (p : Valid F) (cap : (F.filter charged).length ≤ 32 + over F) :
    7 ∈ branchBlocks F := by
  have m : 7 ∈ affected F := by
    apply Classical.byContradiction;intro b
    have c : Clean F [7] := cleanOf F (by decide) (List.Subset.refl _) (by simpa using b)
    have := cleanSeven34 p c
    omega
  apply Classical.byContradiction;intro no
  obtain ⟨d,e⟩ := QuietRoutes.uniqueByMask2567 p 7 (by decide) m no (stripe 0 ||| stripe 3)
    (by decide) (by native_decide)
  have each (z : Nib) (k : z ∈ ([14,13,11,7] : List Nib)) : nib 7 (val d) = z := by
    obtain ⟨g,u,t,v,a,_,b⟩ := highReleases p.ok cap z k
    have f := (e g u t (by simpa [act] using v) (.inl (bne_iff_ne.mp a))).1
    rwa [←f]
  have q := (each 14 (by decide)).symm.trans (each 13 (by decide))
  exact (by decide : (14 : Nib) ≠ 13) q

/-- The original submitted list attains the distinct-key floor when
    the visible and quiet subtotal is 49. The trimmed list has exactly
    the same charged gates in the same order. -/
theorem floor49Any (ok : Computes F) (low : visible F + (F.filter TwoHoles.aux2).length ≤ 49) :
    (F.filter charged).length = 32 + over F ∧ HighReleases F := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,w,fr,_,s,k⟩ := Core.discardZero run
  have v : Valid G := ⟨⟨w,fun x m => k x
    (List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (List.mem_cons_of_mem _)))
    (fun e => (show (0 : Mask) ∉ outputs by native_decide) (e ▸ m))⟩,fr⟩
  have := (s.filter TwoHoles.aux2).length_le
  have := (s.filter Seventh.incoming).length_le
  have := (s.filter charged).length_le
  have := visiblePartition F
  have := visiblePartition G
  have := joint49 v.ok
  have a := (joint49Floor v (by omega)).2.2.2
  have h : G.filter charged = F.filter charged := (s.filter charged).eq_of_length_le (by omega)
  have b : base G = base F := by
    unfold base
    unfold charged at h
    rw [h]
  unfold over at a
  rw [b,h] at a
  refine ⟨?_,highReleases ok ?_⟩ <;> unfold over <;> omega

theorem branch49 (p : Valid F) (low : visible F + (F.filter TwoHoles.aux2).length ≤ 49) :
    7 ∈ branchBlocks F ∧ Joint.paid F 7 = 0 := by
  have c := (floor49Any p.ok low).1
  refine ⟨highBranch p (by omega),?_⟩
  apply Nat.eq_zero_of_not_pos
  intro n
  obtain ⟨x,m,y,i,z,j,rfl,ne,a⟩ := Seventh.initialHigh p n
  have test : inputs.all (fun y => inputs.all (fun z => decide (y ≠ z →
      (y ^^^ z) &&& stripe 7 = y ^^^ z →
      ¬act (y ^^^ z) ∧ nib 7 (y ^^^ z) ≠ 0 ∧ odd (y ^^^ z) = false))) := by native_decide
  obtain ⟨d,e,f⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ i) _ j) ne a
  have := anyEven33 p.ok m d e f
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
