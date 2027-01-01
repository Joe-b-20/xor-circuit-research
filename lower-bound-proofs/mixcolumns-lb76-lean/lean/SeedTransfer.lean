import FreeReach
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open MC.Side (ReachWith)
variable {S : List MC.Side.Val}

theorem fullMixed (p : Valid F) (ij : Triple.Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    ∃ g ∈ M F i j, face i (val g) = face i x ∧ nib i (val g) = nib i x ∧ nib j (val g) = nib j x := by
  obtain ⟨g,h,l,y,z⟩ := (rawOrLive p ij m).resolve_left (fun v => v.2.elim b a)
  have r : nib i (val g) = nib i x := by unfold face at y; bv_decide
  have d : nib i (val g) ≠ 0 := r ▸ a
  have e : nib j (val g) ≠ 0 := z ▸ b
  have q : ¬Triple.terminal g := by
    intro no
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp no).2
    have v : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
      tr.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1) (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v.elim e d
    exact v.elim d e
  exact ⟨g,List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simp [Triple.helper,l,q],bne_iff_ne.mpr d⟩,bne_iff_ne.mpr e⟩⟩,y,r,z⟩

theorem seeded (p : Valid F) (s : Triple.Pair i j)
    (z : ∀ t ∈ MC.Side.targets ++ P F i j, PairSum F i j t → t ∈ S) :
    ∀ t ∈ MC.Side.targets, ReachWith (P F i j) S t := by
  let H := P F i j
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have ok (x : Mask) (u : x ∈ wires F) : nib j x = 0 → ReachWith H S (face i x) := by
    apply ancestors (P:=fun q => nib j q = 0 → ReachWith H S (face i q)) p.ok.1 _ _ u
    · intro a m _ _
      exact .base (faceInputs si (List.mem_map.mpr ⟨a,m,rfl⟩))
    intro g m l r h
    have both := Flow.parents p m
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    by_cases b : face i (val g) ∈ MC.Side.base
    · exact .base b
    have active : nib i (val g) ≠ 0 := by
      intro v
      apply b
      unfold face
      rw [v]
      exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    have same : nib j g.1 = nib j g.2 := by bv_decide
    by_cases a : Triple.quiet g.1
    · have tj : nib j g.1 = 0 := (Prod.mk.inj ((quietView s).mp a)).2
      rw [faceVal,faceQuiet si a];simpa using r (same.symm.trans tj)
    by_cases c : Triple.quiet g.2
    · have tj : nib j g.2 = 0 := (Prod.mk.inj ((quietView s).mp c)).2
      rw [faceVal,faceQuiet si c];simpa using l (same.trans tj)
    have allowed : face i (val g) ∈ MC.Side.targets ∨ face i (val g) ∈ H := by
      by_cases d : face i (val g) ∈ MC.Side.targets
      · exact .inl d
      have live_g : Triple.live g := by simp [Triple.live,feed,a,c,faceActive si b]
      have mg : pureHelper i j g := by simp [pureHelper,aux,live_g,b,d,h]
      exact .inr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,mg⟩,rfl⟩)
    by_cases v : nib j g.1 = 0
    · rw [faceVal];apply ReachWith.step (l v) (r (same.symm.trans v))
      rw [←faceVal];exact allowed
    apply ReachWith.seed
    apply z _ (List.mem_append.mpr allowed)
    have n : nib j g.2 ≠ 0 := fun q => v (same.trans q)
    have e : (face i (val g)).extractLsb' 0 4 = nib i (val g) := by unfold face;bv_decide
    by_cases w : nib i g.1 = 0
    · obtain ⟨k,q,_,d,_⟩ := fullMixed p s both.2 (by bv_decide) n
      exact .inr ⟨k,q,by bv_decide⟩
    obtain ⟨t,o,f,d,u₁⟩ := fullMixed p s both.1 w v
    by_cases a : nib i g.2 = 0
    · exact .inr ⟨t,o,by bv_decide⟩
    obtain ⟨k,q,a₁,d₁,u₂⟩ := fullMixed p s both.2 a n
    exact .inl ⟨t,o,k,q,by bv_decide,by bv_decide,by rw [f,a₁,faceVal]⟩
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
  obtain ⟨v,k⟩ := List.mem_filter.mp u
  exact ok _ (p.ok.2 _ v) (beq_iff_eq.mp k)

theorem seededFree (p : Valid F) (s : Triple.Pair i j) :
    ∀ t ∈ MC.Side.targets, ReachWith (P F i j) (P F i j ++ D F i j) t := by
  apply seeded p s
  intro t h a
  rcases List.mem_append.mp h with l|l
  · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨l,decide_eq_true a⟩))
  exact List.mem_append.mpr (.inl l)

end
end MC.Cut.Strip.Fold.Triad.TwoGap
