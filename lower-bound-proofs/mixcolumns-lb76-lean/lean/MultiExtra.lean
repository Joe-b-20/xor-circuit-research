import MultiBounds

namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {i : Nat}
private def exGenerators (F : List Gate) (i : Nat) : List Mask :=
  (F.filter (joining F i)).map (fun g => outside i (val g))

private theorem exGenerator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem exPure (p : Valid F) (hi : i ∈ positions)
    (m : x ∈ stage F) (nz : x &&& belt i ≠ 0) :
    outside i x ∈ Innovations.sums (exGenerators F i) := by
  have localize (j : Nat) (s : j ∈ positions) (n : x &&& stripe j ≠ 0) : x &&& stripe j = x := by
    have h : nib j x ≠ 0 := by
      intro z
      exact n (by simpa using MC.Cut.extract j s x 0 (z.trans (nib0 j).symm))
    exact (stageInfo p.fr).2.2.1 x m j s h
  unfold belt at nz
  have e : outside i x = 0 := by
    unfold outside belt
    by_cases z : x &&& stripe i = 0
    · have n : x &&& stripe ((i+1)%8) ≠ 0 := by bv_decide
      have h := localize _ (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8))) n
      bv_decide
    · have h := localize i hi z
      bv_decide
  rw [e]
  exact Innovations.zero _

/-- For a wire meeting the belt, its complementary projection belongs to
the span of the joining gates. Both nonzero summands can propagate this
property even when their supports overlap. -/
private theorem exPropagation (p : Valid F) (hi : i ∈ positions) (m : x ∈ wires F) :
    x &&& belt i ≠ 0 → outside i x ∈ Innovations.sums (exGenerators F i) := by
  apply ancestors (P := fun y =>
    y &&& belt i ≠ 0 → outside i y ∈ Innovations.sums (exGenerators F i)) p.ok.1 _ _ m
  · intro y my _
    exact exPure p hi ((stageInfo p.fr).1 my)
  · intro g mg left right nz
    by_cases st : val g ∈ stage F
    · exact exPure p hi st nz
    by_cases z : g.1 &&& belt i = 0 ∨ g.2 &&& belt i = 0
    · have w : g ∈ F.filter (joining F i) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz,st⟩⟩
      exact exGenerator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside i (val g) = outside i g.1 ^^^ outside i g.2 by
      unfold outside val; bv_decide]
    exact Innovations.add a b

private theorem vanishes {L : Word} {k : Nat} (h : ∀ x ∈ L, x &&& stripe k = 0)
    (m : x ∈ Innovations.sums L) : x &&& stripe k = 0 := by
  induction L generalizing x with
  | nil => simp [Innovations.sums] at m; rw [m]; exact BitVec.zero_and
  | cons y ys ih =>
    have t : ∀ z ∈ ys, z &&& stripe k = 0 := fun z mz => h z (List.mem_cons_of_mem _ mz)
    rcases List.mem_append.mp m with l | r
    · exact ih t l
    · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp r
      have u := ih t mb
      have v := h y List.mem_cons_self
      bv_decide

/-- Equality in the external-rank count forces every active wire to
vanish off the support of the projected active outputs. -/
theorem saturated (p : Valid F) (s : i ∈ positions)
    (b : (F.filter (joining F i)).length ≤ rank i)
    {k : Nat} (h : ∀ y ∈ external i, y &&& stripe k = 0)
    (m : x ∈ wires F) (a : x &&& belt i ≠ 0) : outside i x &&& stripe k = 0 := by
  obtain ⟨L,len,sub,nd,_⟩ := rank_exact s
  have inc : Innovations.sums L ⊆ Innovations.sums (exGenerators F i) := by
    apply Innovations.included
    intro y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (sub my)
    obtain ⟨o,nz⟩ := List.mem_filter.mp mz
    exact exPropagation p s (p.ok.2 _ o) (bne_iff_ne.mp nz)
  have lim : (Innovations.sums (exGenerators F i)).length ≤ (Innovations.sums L).length := by
    rw [Innovations.sumsize,Innovations.sumsize,len,exGenerators,List.length_map]
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr b
  have perm := Footprint.permOfLen nd inc lim
  exact vanishes (L:=L) (fun y my => h y (sub my))
    (perm.symm.subset (exPropagation p s m a))

theorem extra6 (p : Valid F) (g : Gate) (m : g ∈ F) (a : involved 2 g)
    (b : Physical.active 6 g) : 29 ≤ (F.filter (involved 2)).length := by
  apply Nat.le_of_not_gt
  intro n
  have s : 2 ∈ positions := by decide
  have h := separated F 2
  have r : 18 ≤ (F.filter (both 2)).length := firstCost p.ok s
  have lim : (F.filter (joining F 2)).length ≤ rank 2 := by
    change _ ≤ 10
    omega
  have off : (external 2).all (fun y => y &&& stripe 6 == 0) = true := by native_decide
  have w : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem m))
  have z := saturated (k:=6) p s lim
    (fun y my => beq_iff_eq.mp (List.all_eq_true.mp off y my)) w (bne_iff_ne.mp a)
  have disj : belt 2 &&& stripe 6 = 0 := by decide
  have nz : val g &&& stripe 6 ≠ 0 := bne_iff_ne.mp b
  unfold outside at z
  bv_decide

end MC.Cut.Strip.Fold.Triad.Multi
