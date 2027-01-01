import MaskRigidity

namespace MC.Cut.Strip.Fold.Triad.SingleSupport
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes Physical
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {i : Nat} {x : Mask}

private def generators (F : List Gate) (i : Nat) : List Mask :=
  (F.filter (joining F i)).map (fun g => Physical.outside i (val g))

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem pure_outside (p : Valid F) (s : i ∈ positions)
    (m : x ∈ stage F) (nz : x &&& stripe i ≠ 0) :
    Physical.outside i x ∈ Innovations.sums (generators F i) := by
  have hn : nib i x ≠ 0 := by
    intro h
    exact nz (by simpa using MC.Cut.extract i s x 0 (h.trans (nib0 i).symm))
  have h : x &&& stripe i = x := (stageInfo p.fr).2.2.1 x m i s hn
  rw [show Physical.outside i x = 0 by unfold Physical.outside; bv_decide]
  exact Innovations.zero _

/-- For a wire meeting the stripe, its complementary projection belongs to
the span of the joining gates. Both nonzero summands can propagate this
property even when their supports overlap. -/
private theorem propagation (p : Valid F) (s : i ∈ positions) (m : x ∈ wires F) :
    x &&& stripe i ≠ 0 → Physical.outside i x ∈ Innovations.sums (generators F i) := by
  apply ancestors (P := fun y =>
    y &&& stripe i ≠ 0 → Physical.outside i y ∈ Innovations.sums (generators F i)) p.ok.1 _ _ m
  · intro y my _
    exact pure_outside p s ((stageInfo p.fr).1 my)
  · intro g mg left right nz
    by_cases st : val g ∈ stage F
    · exact pure_outside p s st nz
    by_cases z : g.1 &&& stripe i = 0 ∨ g.2 &&& stripe i = 0
    · have w : g ∈ F.filter (joining F i) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz,st⟩⟩
      exact generator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show Physical.outside i (val g) = Physical.outside i g.1 ^^^ Physical.outside i g.2 by
      unfold Physical.outside val; bv_decide]
    exact Innovations.add a b

private def selected (i : Nat) : List Mask :=
  (primary (col i)).take 3 ++ primary (col ((i+1)%8))

/-- Three outputs in the current column and four in the next have
independent projections off stripe i, for each of the eight choices of i. -/
private theorem certificate : ∀ i ∈ positions, (selected i).length = 7 ∧
    (selected i).all (fun x => x &&& stripe i != 0) = true ∧
    (Innovations.sums ((selected i).map (Physical.outside i))).Nodup := by
  native_decide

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


theorem supported (p : Valid F) (s : i ∈ positions)
    (b : (F.filter (Physical.active i)).length ≤ 15)
    {k : Nat} (h : (selected i).all (fun y => y &&& stripe k == 0))
    (d : stripe i &&& stripe k = 0)
    (m : x ∈ wires F) (a : x &&& stripe i ≠ 0) : x &&& stripe k = 0 := by
  obtain ⟨len,nz,nd⟩ := certificate i s
  have out : selected i ⊆ outputs := by
    intro y t
    rcases List.mem_append.mp t with l|r
    · exact RankEdit.over i s (List.mem_of_mem_take l)
    exact RankEdit.over _ (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8))) r
  have inc : Innovations.sums ((selected i).map (Physical.outside i)) ⊆
      Innovations.sums (generators F i) := by
    apply Innovations.included
    intro y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
    exact propagation p s (p.ok.2 _ (out mz)) (bne_iff_ne.mp (List.all_eq_true.mp nz _ mz))
  have lim : (Innovations.sums (generators F i)).length ≤
      (Innovations.sums ((selected i).map (Physical.outside i))).length := by
    rw [Innovations.sumsize,Innovations.sumsize,List.length_map,len,generators,List.length_map]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr
    have := eight p s
    have := counts F i
    omega
  have perm := Footprint.permOfLen nd inc lim
  have off : ∀ y ∈ (selected i).map (Physical.outside i), y &&& stripe k = 0 := by
    intro y t
    obtain ⟨v,o,rfl⟩ := List.mem_map.mp t
    have := beq_iff_eq.mp (List.all_eq_true.mp h _ o)
    unfold Physical.outside;bv_decide
  have := vanishes off (perm.symm.subset (propagation p s m a))
  unfold Physical.outside at this;bv_decide

theorem away05 (p : Valid F)
    (c : (F.filter (activePair 0 5)).length ≤ 30) (g : Gate) (m : g ∈ F)
    (u : Physical.active 0 g) (v : activePair 5 6 g) : False := by
  have r := MaskBound.plus p MaskBound.cert05 (by native_decide) c (by decide) (by decide)
  have a : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem m))
  rcases Bool.or_eq_true_iff.mp v with e|e
  · exact bne_iff_ne.mp e (supported p (k:=5) (by decide) r (by native_decide)
      (by decide) a (bne_iff_ne.mp u))
  exact bne_iff_ne.mp e (supported p (k:=6) (by decide) r (by native_decide)
    (by decide) a (bne_iff_ne.mp u))
end MC.Cut.Strip.Fold.Triad.SingleSupport

namespace MC.Cut.Strip.Fold.Triad.SingleSupport
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes Physical
variable {F : List Gate}
theorem away36 (p : Valid F)
    (c : (F.filter (activePair 3 6)).length ≤ 30) (g : Gate) (m : g ∈ F)
    (v : activePair 3 4 g) (u : Physical.active 6 g) : False := by
  have a : activePair 6 3 = activePair 3 6 := by funext g; simp [activePair,Bool.or_comm]
  have cert : MaskBound.supports (stripe 6 ||| stripe 3)
      [3, 4, 6, 11, 12, 14, 15, 19, 20, 22, 23, 28, 7, 31] 30 := by
    rw [BitVec.or_comm];exact MaskBound.cert36
  have r := MaskBound.plus p cert (by native_decide) (by rw [a];exact c) (by decide) (by decide)
  have t : val g ∈ wires F := List.mem_append.mpr (.inl (List.mem_map_of_mem m))
  rcases Bool.or_eq_true_iff.mp v with e|e
  · exact bne_iff_ne.mp e (supported p (k:=3) (by decide) r (by native_decide)
      (by decide) t (bne_iff_ne.mp u))
  exact bne_iff_ne.mp e (supported p (k:=4) (by decide) r (by native_decide)
    (by decide) t (bne_iff_ne.mp u))
end MC.Cut.Strip.Fold.Triad.SingleSupport
