import SeedTransfer
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
open MC.Side (ReachWith)
variable {S : List MC.Side.Val}


theorem exitNotStage (p : Valid F) (s : Triple.Pair i j) (m : g ∈ F)
    (same : nib j g.1 = nib j g.2) (v : nib j g.1 ≠ 0) (active : nib i (val g) ≠ 0) :
    val g ∉ stage F := by
  intro h
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have sj : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have ip : i ∈ positions := by rcases si with rfl|rfl <;> decide
  have jp : j ∈ positions := by rcases sj with rfl|rfl <;> decide
  have disj : stripe i &&& stripe j = 0 := by rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨a,b⟩ := (stageInfo p.fr).2.2.2.1 g m h
  have ua := (stageInfo p.fr).2.2.1 _ a j jp v
  have ub := (stageInfo p.fr).2.2.1 _ b j jp (fun e => v (same.trans e))
  unfold localTo at ua ub
  exact active (nibEmpty ip (by unfold val;bv_decide))

theorem seededAt (p : Valid F) (s : Triple.Pair i j)
    (z : ∀ g ∈ F, Core.reaches F (Core.singleBlock i) (val g) →
      nib j g.1 = nib j g.2 → nib j g.1 ≠ 0 → val g ∉ stage F →
      face i (val g) ∈ MC.Side.targets ++ P F i j → ¬Triple.quiet g.1 → ¬Triple.quiet g.2 →
      face i (val g) ∈ S) :
    ∀ t ∈ MC.Side.targets, ReachWith (P F i j) S t := by
  let H := P F i j
  have si : i = 0 ∨ i = 3 := s.imp And.left And.left
  have ok (x : Mask) (u : x ∈ wires F) : Core.reaches F (Core.singleBlock i) x → nib j x = 0 → ReachWith H S (face i x) := by
    apply ancestors (P:=fun q => Core.reaches F (Core.singleBlock i) q → nib j q = 0 → ReachWith H S (face i q)) p.ok.1 _ _ u
    · intro a m _ _ _
      exact .base (faceInputs si (List.mem_map.mpr ⟨a,m,rfl⟩))
    intro g m hl hr ax h
    obtain ⟨a₁,a₂⟩ := Core.follow m ax
    have l := hl a₁
    have r := hr a₂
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
    exact .seed (z g m ax same v (exitNotStage p s m same v active)
      (List.mem_append.mpr allowed) a c)
  have need : MC.Side.targets ⊆ (primary (col i) ++ primary (col (i+1))).map (face i) := by
    rcases si with rfl|rfl <;> native_decide
  have clean : ∀ x ∈ primary (col i) ++ primary (col (i+1)), nib j x = 0 := by
    suffices k : (primary (col i) ++ primary (col (i+1))).all (fun x => nib j x == 0) from fun _ m => beq_iff_eq.mp (List.all_eq_true.mp k _ m)
    rcases s with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp (need m)
  have n := clean _ u
  rcases List.mem_append.mp u with a|a
  · have e : i ∈ positions := by rcases si with rfl|rfl <;> decide
    exact (ok x (p.ok.2 _ (RankEdit.over i e a)) ⟨i,e,by rcases si with rfl|rfl <;> decide,x,a,.here⟩) n
  have e : i+1 ∈ positions := by rcases si with rfl|rfl <;> decide
  exact (ok x (p.ok.2 _ (RankEdit.over _ e a)) ⟨i+1,e,by rcases si with rfl|rfl <;> decide,x,a,.here⟩) n
end
end MC.Cut.Strip.Fold.Triad.TwoGap
